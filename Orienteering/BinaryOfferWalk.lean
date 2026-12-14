import Orienteering.BinaryPatchOffer

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {edge t₀ : V × V} {allowed : V × V → Bool}

def offerRoom (k n : Nat) := k+n+2*Evaluation.tourRoom n+2*(n+2*(n+1))

def offerWalk (I : Instance V) (T : Tables V) (k n j : Nat) (plan : Completion.Plan V)
    (xs : List V) (es : List (V × V)) :=
  let a := patched I T k n j plan es
  let c := Evaluation.throughChord I plan.x plan.y plan.H es
  let z := offer T (offerRoom k n) plan xs c.out a.out
  (⟨z.out,a.work+Movement.scale k*c.work+z.work+8⟩ : Eval _)

def offerWalkCost (k n j : Nat) :=
  patchedCost k n j+Movement.scale k*Evaluation.chordWork n+offerCost (offerRoom k n)+8

theorem offer_walk (u : Data k T I B) (hi : I.vertices.length ≤ n)
    (len : es.length ≤ n) (s : Evaluation.PlanSize plan n) (hx : xs.length ≤ n) (j : Nat) :
    let y := offerWalk I T k n j plan xs es
    y.out = (Evaluation.offerWalk I plan j xs es).out ∧ y.work ≤ offerWalkCost k n j := by
  obtain ⟨e,t,h⟩ := patched_spec u hi len s j
  have cnt : (Evaluation.throughChord I plan.x plan.y plan.H es).out.length ≤ 2*(n+2*(n+1)) := by
    rw [Evaluation.through_eq]
    exact Nat.le_trans (Discount.Gap.joined_size ..) (Nat.mul_le_mul_left _
      (Nat.add_le_add s.paths (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))))
  have le : n ≤ offerRoom k n := by unfold offerRoom;omega
  obtain ⟨g,w⟩ := offer_spec (ys:=(Evaluation.throughChord I plan.x plan.y plan.H es).out)
    (zs:=(patched I T k n j plan es).out) u (by unfold offerRoom;omega : k ≤ offerRoom k n)
    (Nat.le_trans s.gaps le) (Nat.le_trans hx le) (by unfold offerRoom;omega)
    (by unfold offerRoom;omega)
  have d := Evaluation.through_le hi len s.paths plan.x plan.y
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add t (Nat.mul_le_mul_left _ d)) w) _⟩
  simp only [offerWalk,g]
  simp only [e,Evaluation.offerWalk,entry,choice,decide_eq_true_eq]
end Mixing

end Orienteering.Binary
