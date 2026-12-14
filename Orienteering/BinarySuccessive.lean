import Orienteering.BinarySwapEdges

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
open Growth.Meter (Result)
open Evaluation (PlanSize)
variable {state : Growth.State V} {extra : Nat} {ms : Moves V}
open DP Growth.Param Growth.Param.Wood.Measure
open Growth.Completion.Virtual Discount.Recovery
open Prune (Pairs)

def successive (T : Tables V) (k n c m b : Nat) (I : Instance V) (plan : Completion.Plan V)
    (f g : Journal V) (a : Growth.Record V) (rules : List (V → Bool)) (j : Nat)
    (xs : List V) (q : Fraction) : Nat → Result (List (DP.Arc V))
  | 0 => ⟨[],1⟩
  | i+1 =>
    let v := snapshot T k c m b n n plan.H f g q (i+1)
    let u := snapshot T k c m b n n plan.H f g q i
    let z := swapEdges T k n I plan a rules j xs u.out v.out u.out.links
    Evaluation.joinRows (Evaluation.charged (v.work+u.work+8) z)
      (successive T k n c m b I plan f g a rules j xs q i)

theorem PairReady.times (r : PairReady T I k n j w c m b f g a d q η)
    (le : plan.n ≤ n) (sz : plan.H.length ≤ n)
    (rules : List (V → Bool)) (xs : List V) (l : i ≤ m) :
    Sim n w (successive T k n c m b I plan f g a rules j xs q i)
      (Evaluation.successive I plan a d rules j xs η i) := by
  induction i with
  | zero => exact Sim.same n w ⟨[],1⟩
  | succ i ih =>
    obtain ⟨_,data⟩ := r.data
    have z := Nat.le_trans (Nat.le_succ i) l
    obtain ⟨eu,tu⟩ := snapshot_spec data r.first r.last r.start r.stop sz r.tick z
    obtain ⟨ev,tv⟩ := snapshot_spec data r.first r.last r.start r.stop sz r.tick l
    rw [successive,Evaluation.successive]
    apply Sim.join
    · simp only [ev,eu]
      apply Sim.pre (r.toReady.swap le r.comparison a rules xs _ _ _)
      have x := Nat.le_trans tu r.price
      have y := Nat.le_trans tv r.price
      rw [Nat.mul_add,Nat.succ_mul w 8]
      omega
    · exact ih z

end Mixing

end Orienteering.Binary
