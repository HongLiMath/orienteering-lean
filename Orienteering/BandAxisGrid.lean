import Orienteering.BandAxisCap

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

variable {F C Q : Nat}


variable {f : V → Bool}

theorem local_bound (nn : 0 ≤ β) (ap : 0 ≤ α) (ratio : β ≤ (F:Rat)*α)
    (L : DP.Labels V) (i j : Nat) (a x y : V)
    (fit : ∀ v, f v → I.d x v ≤ envelope I β)
    (bd : Bounded M U w) (eq : us = posts x y w) :
    let J := localMetric I L i j a x us β nn f
    ∀ v, J.d x v ≤ ((factor M F*(J.vertices.length+1):Nat):Rat)*α := by
  intro J v
  have small : us.length ≤ 2*M := by rw [eq]; exact posts_bound x y bd
  let K := baseMetric I L i j x f
  let E := focused K x (available I a x us β f)
  have near (u : V) : I.d x (rep I a x us β f u) ≤ envelope I β := by
    have h : 0 ≤ envelope I β := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    unfold rep
    rw [retract]
    split
    · exact fit _ (by assumption)
    rw [I.diag]
    exact h
  have dist (u v : V) : E.d u v ≤ 2*envelope I β := by
    let l := rep I a x us β f u
    let r := rep I a x us β f v
    change I.d l r ≤ _
    have hl : I.d x l ≤ envelope I β := near u
    have hr : I.d x r ≤ envelope I β := near v
    have sub := I.triangle l x r
    rw [I.symm l x] at sub
    grind
  have verts : J.vertices = I.vertices :=
    (common_profiles K (axis I a x f) x nn us).1
  rw [verts]
  apply Rat.le_trans (restricted_distance E (coord I a x us β f) nn dist us x v)
  exact cap_calc small ap nn ratio _

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
