import Orienteering.BandAxisChronology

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

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}


omit [DecidableEq V] in
theorem no_earlier (nd : vs.Nodup) (first : Strip.starts x vs) (h : Precedes vs u x) : u = x := by
  obtain ⟨ls,rfl⟩ := first
  rcases h with eq|m
  · exact eq
  have bad := (List.nodup_cons.mp nd).1
  rcases List.mem_append.mp m with m|m
  · obtain ⟨w,mw,eq⟩ := List.mem_map.mp m
    exact False.elim (bad ((Prod.mk.inj eq).2 ▸ mw))
  exact False.elim (bad (Carve.Band.ends_mem m).2)

omit [DecidableEq V] in
theorem no_later (nd : vs.Nodup) (last : Strip.ends y vs) (h : Precedes vs y u) : u = y := by
  obtain ⟨ls,rfl⟩ := last
  rcases h with eq|m
  · exact eq.symm
  have bad (my : y ∈ ls) := (List.nodup_append.mp nd).2.2 y my y (.head _) rfl
  rcases (Strip.pairs_join ..).mp m with m|m|m
  · exact False.elim (bad (Carve.Band.ends_mem m).1)
  · simp [Orienteering.Grid.pairs] at m
  exact False.elim (bad m.1)

omit [DecidableEq V] in
theorem has_two (nd : (chain x es).Nodup) (ne : es ≠ []) (u : V) :
    ∃ v ∈ chain x es, v ≠ u := by
  cases es with
  | nil => contradiction
  | cons e es =>
    by_cases eq : x = u
    · subst u
      refine ⟨e.2,.tail _ (.head _),?_⟩
      intro he
      exact (List.nodup_cons.mp nd).1 (he ▸ (List.Mem.head _ : e.2 ∈ (e::es).map Prod.snd))
    exact ⟨x,.head _,eq⟩

def Beside (vs us : List V) (e : V × V) :=
  (∀ u ∈ us, Precedes vs u e.1) ∨ (∀ u ∈ us, Precedes vs e.2 u)

omit [DecidableEq V] in
theorem strict_sides (nd : vs.Nodup) (ed : Strip.Ends x y vs)
    (sub : (chain z es).Sublist vs) (ne : es ≠ [])
    (each : ∀ e ∈ bs, Beside vs (chain z es) e) :
    BeforeOrAfter x y bs vs (chain z es) := by
  intro e m
  rcases each _ m with l|r
  · refine .inl ⟨?_,l⟩
    intro eq
    obtain ⟨u,mu,h⟩ := has_two (nd.sublist sub) ne x
    exact h (no_earlier nd ed.1 (by rw [← eq]; exact l _ mu))
  refine .inr ⟨?_,fun v m => (r v m).imp_left Eq.symm⟩
  intro eq
  obtain ⟨u,mu,h⟩ := has_two (nd.sublist sub) ne y
  exact h (no_later nd ed.2 (by rw [← eq]; exact r _ mu))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
