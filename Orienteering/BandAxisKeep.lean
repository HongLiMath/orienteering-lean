import Orienteering.BandAxisContents

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

structure Preserved (I J : Instance V) (a x y : V) (p : V → Rat) (vs : List V)
    (bs : Pairs V) : Prop where
  agrees : ∀ us : List V, us ⊆ vs → BeforeOrAfter x y bs vs us → Agrees I J us
  lower : ∀ u ∈ vs, ∀ v ∈ vs, I.d u v ≤ J.d u v
  axis : ∀ z ∈ vs, p z = I.d a z

theorem preserve (nn : 0 ≤ β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β (posts x y w) vs)
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (keep : ∀ z ∈ vs, f z) :
    Preserved I (localMetric I L i j a x (posts x y w) β nn f) a x y
      (coord I a x (posts x y w) β f) vs (gaps w.steps) := by
  refine ⟨fun _ sub h => window_agreement nn L i j hit ord keep sub (position hit ord h),
    ?_,fun _ m => coord_eq hit keep m x⟩
  intro u m v n
  have h := lower_distance I L i j a x (posts x y w) nn f u v
  rw [rep_eq hit keep m,rep_eq hit keep n] at h
  exact h

theorem Windows.positioned (h : Windows c I a x y g vs (gaps w.steps) ps es n)
    (hit : Contacts I a R β (posts x y w) vs)
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β) :
    ∀ z ∈ centres ps, ∀ e ∈ gaps w.steps,
    (e.1 ≠ x ∧ I.d a z ≤ I.d a e.1 + β) ∨ (e.2 ≠ y ∧ I.d a e.2 ≤ I.d a z + β) := by
  induction h with
  | stop => simp [centres]
  | gap _ _ ih => exact ih
  | win st _ sides _ _ _ _ _ _ _ ih =>
    intro z mz e me
    rcases List.mem_append.mp mz with m|m
    · have k := st.pins (List.mem_append.mpr (.inl m))
      rcases position hit ord sides e me with ⟨ne,l⟩|⟨ne,r⟩
      · exact .inl ⟨ne,l _ k⟩
      exact .inr ⟨ne,r _ k⟩
    exact ih _ m _ me

theorem Windows.aligned (h : Windows c I a x y g vs (gaps w.steps) w.steps es n)
    (hit : Contacts I a R β (posts x y w) vs)
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (first : x = beginAt y w.steps) (mark : mandatory x y w ⊆ w.anchors) :
    Aligned I a x y β w ∧ roots w.steps ⊆ w.anchors := by
  refine ⟨⟨first,mark (.head _),mark (.tail _ (.head _)),?_,ord,h.positioned hit ord⟩,?_⟩
  · exact fun _ m => mark (.tail _ (.tail _ (List.mem_append.mpr (.inl m))))
  exact fun _ m => mark (.tail _ (.tail _ (List.mem_append.mpr (.inr m))))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
