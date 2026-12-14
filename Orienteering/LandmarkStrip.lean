import Orienteering.LandmarkCollect

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}


/-- A long segment used in the proof must stay in a single strip.
No restriction is placed on the other strips. -/
def Contains (I : Instance V) (a : V) (R : Rat) (c : Config) (vs : List V) :=
  ∃ u v xs, LongSegment I c u v xs ∧ Strip.Small I a R (route u v xs) ∧
    List.IsInfix (route u v xs) vs

omit [DecidableEq V] in
theorem short_prefix (sm : Strip.Small I a R vs) (big : 6*R < I.d a y - I.d a x)
    (sub : List.IsPrefix vs ((ls++[x])++y::rs)) :
    List.IsPrefix vs (ls++[x]) := by
  induction ls generalizing vs with
  | nil =>
    obtain ⟨ps,eq⟩ := sub
    cases vs with
    | nil => exact List.nil_prefix
    | cons z vs =>
      cases vs with
      | nil =>
        have same := (List.cons.inj eq).1
        rw [same]
        exact List.prefix_refl _
      | cons w ws =>
        have first := (List.cons.inj eq).1
        have second := (List.cons.inj (List.cons.inj eq).2).1
        have le := sm.1
        rw [first,second] at le
        exact False.elim (Rat.not_le.mpr big le)
  | cons z ls ih =>
    cases vs with
    | nil => exact List.nil_prefix
    | cons w ws =>
      obtain ⟨ps,eq⟩ := sub
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      have tail : Strip.Small I a R ws := by
        cases ws with
        | nil => trivial
        | cons k ks => exact sm.2
      obtain ⟨qs,v⟩ := ih tail ⟨ps,h⟩
      exact ⟨qs,congrArg (List.cons _) v⟩

omit [DecidableEq V] in
theorem short_infix (sm : Strip.Small I a R vs) (big : 6*R < I.d a y - I.d a x)
    (sub : List.IsInfix vs ((ls++[x])++y::rs)) :
    List.IsInfix vs (ls++[x]) ∨ List.IsInfix vs (y::rs) := by
  induction ls with
  | nil =>
    rcases List.infix_cons_iff.mp sub with pre | suf
    · exact .inl (short_prefix (ls := []) sm big pre).isInfix
    exact .inr suf
  | cons z ls ih =>
    rcases List.infix_cons_iff.mp sub with pre | suf
    · exact .inl (short_prefix (ls := z::ls) sm big pre).isInfix
    exact (ih suf).imp_left (fun h => List.infix_cons h)

omit [DecidableEq V] in
theorem Contains.split (h : Contains I a R c ((ls++[x])++y::rs))
    (big : 6*R < I.d a y - I.d a x) :
    Contains I a R c (ls++[x]) ∨ Contains I a R c (y::rs) := by
  obtain ⟨u,v,xs,long,sm,sub⟩ := h
  rcases short_infix sm big sub with l | r
  · exact .inl ⟨u,v,xs,long,sm,l⟩
  exact .inr ⟨u,v,xs,long,sm,r⟩

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
