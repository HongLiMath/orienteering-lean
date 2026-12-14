import Orienteering.BitsFlowPoly

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

open Growth.Param Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable [DecidableEq V] {tree : Wood V}
variable {A : V → Bool} {lam L : Rat} {Z : Zone V}
variable {jobs : List Job} {η : Rat} {G : Nat}
open Discount.Carve.Band.Boundary.Whole.Sweep.Metered

theorem PivotData.mono {z : Discount.State V (Key V)} (a : PivotData b I g bs z)
    (le : b ≤ c) : PivotData c I g bs z where
  arc := fun e m => (a.arc e m).mono le
  mass := fun q => (a.mass q).mono le
  rate := fun d dir => (a.rate d dir).mono le
  ratios := by
    intro d dir
    obtain ⟨s,u⟩ := a.ratios d dir
    exact ⟨fun r m => ⟨(s r m).1.mono le,(s r m).2.mono le⟩,fun vs h => (u vs h).mono le⟩

/-- A single bound for the recurrent rational quantities of a flow call. -/
structure FlowSize (B n k p j m : Nat) (I : Instance V) (g : V × V → Rat)
    (bs : List (Block V)) (qs : List (V × V)) : Prop where
  values : ∀ i ≤ iterations qs n p,
    ∀ q ∈ pricesAt I g qs n j m (ceilingRate qs n p) (initial bs) i, Size B q.2
  paths : ∀ i ≤ iterations qs n p, ∀ us : List (V × V), us.length ≤ n+1 →
    let K := (ceilingRate qs n p : Rat)
    let ps := pricesAt I g qs n j m K (initial bs) i
    Size B (total (fun e => (Fraction.quote g j K e ps).out) us)
  residual : ∀ e, Size B (Discount.residual g bs e)
  rounding : ∀ i ≤ 2*(bs.length+(fractionalRun I g j m bs qs n p).out.length)+1,
    PivotData B I g bs (afterMoves I g bs qs n k p j m i)

theorem FlowTrace.bound (a : FlowTrace b n k p j m I g bs qs)
    (le : flowBits b n k p m ≤ c) : FlowSize c n k p j m I g bs qs := by
  unfold flowBits at le
  exact ⟨fun i h q mem => ((a.prices i h).value q mem).mono (by omega),
    fun i h es l => (a.paths i h es l).mono (by omega),
    fun e => (a.residual e).mono (by omega), fun i h => (a.rounding i h).mono (by omega)⟩

def zoneBound (B : Nat) (I : Instance V) (A : V → Bool) (L : Rat) (Z : Zone V)
    (qs : List (V × V)) (n k p j : Nat) (lam : Rat) :=
  let N := I.vertices.length
  let vs := zoneBlocks I A lam Z qs j
  FlowSize B n k p (blockVisit N j) (frameRoom N) I (zoneCost I Z qs n p L vs) vs qs

end Orienteering.Bits
