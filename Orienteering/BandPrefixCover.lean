import Orienteering.BandPrefixTrip

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

omit [DecidableEq V] in
theorem tour_nonneg (J : Instance V) (u : V) (vs : List V) : 0 ≤ detour J u vs := by
  cases vs with
  | nil => exact Rat.le_refl
  | cons v vs =>
    have le := round_trip (front:=v::vs) J u (List.mem_cons_self ..)
    have := J.nonneg u v
    grind

theorem old_fee (J I : Instance V) (x y u : V) (A : V → Bool) (Z : Zone V)
    (ds : Pairs V) (n : Nat) (front : List V) (pos : 0 ≤ l) :
    4*l*(level J A x Z ds n l-reward I x y []) ≤ prefixFee I J x y u l front := by
  have sub : level J A x Z ds n l ≤ value J J.vertices := value_mono J (fun w _ => J.complete w)
  have le := Rat.mul_le_mul_of_nonneg_left (show level J A x Z ds n l-reward I x y [] ≤
      value J J.vertices-reward I x y [] by grind) pos
  have a := tour_nonneg J u front
  have b := tour_nonneg J u front.dropLast
  unfold prefixFee prior
  grind

/-- A closed prefix with this much room covers every set of prizes
that is contained in the old pins together with that prefix. It is
irrelevant which other vertices are deleted first. -/
theorem set_bound (I : Instance V) (a x y : V) (R : Rat) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    u = x ∨ u = y →
    prefixFee I J x y u l front ≤ allowance I a x y R →
    ∀ zs, (∀ z ∈ zs, (B z = true ∨ onPath H z) ∨ z ∈ front) →
      value J zs ≤ ceiling I a R x y := by
  intro M J ds B m l r pair H G u pin front back eq base pay zs cover
  have pos := nonneg_rates J B x (ends pair).1
  by_cases gap : zs ⊆ Growth.Completion.keep J H (Growth.run J B l).periods
  · have le := old_fee J I x y u B (zoneOf M B) ds (m+1) front pos
    exact Rat.le_trans (value_mono J (fun _ m => gap m))
      (ceiling_ge (row_mem I R x y l (ends pair).1) (Rat.le_trans le pay))
  obtain ⟨p,mp,d,md,_,hit,sub,_,_⟩ :=
    joint_view J (mark_start x y x y ds) pin y pos H front zs cover gap
  have row := view_mem I R x y l r pair u pin front back eq p mp d md
  exact Rat.le_trans (value_mono J (fun _ m => sub m))
    (ceiling_ge row (Rat.le_trans (fee_le I J pos base hit) pay))

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
