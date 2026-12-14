import Orienteering.BitsFlowInputs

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

/-- A prefix of the actual rounding computation in integerArcs.
Each edge occurrence is given its own index, including repeated edges. -/
def afterMoves (I : Instance V) (g : V × V → Rat) (bs : List (Block V))
    (qs : List (V × V)) (n k p j m i : Nat) :=
  let arcs := (fractionalRun I g j m bs qs n p).out.zipIdx
  let K := roundingRoom n k p m
  let f := fun e : Key V => residual g bs e.1
  (Rounding.process K (residualWork j m) I Prod.fst f
    ⟨arcs,bs,[],fun _ => amount (iterations qs n p)⟩ i).out

def flowWeightBits (n k p m : Nat) :=
  Fraction.count n k p + roundingRoom n k p m * stepBits (roundingRoom n k p m)

theorem flow_rounding (hi : I.vertices.length ≤ n) (len : qs.length ≤ k)
    (sz : bs.length ≤ m) (h : ∀ r ∈ bs, Size b r.weight) (g : V × V → Rat) (p j i : Nat)
    (le : i ≤ 2*(bs.length + (fractionalRun I g j m bs qs n p).out.length)+1) :
    RoundingBounds (roundingRoom n k p m) b (flowWeightBits n k p m)
      (afterMoves I g bs qs n k p j m i) := by
  let arcs := (fractionalRun I g j m bs qs n p).out.zipIdx
  let R := roundingRoom n k p m
  have len' := (fraction_spec I g j p hi len sz).2
  have ae : arcs.length ≤ R := by
    unfold R arcs roundingRoom
    rw [List.length_zipIdx]
    omega
  have be : bs.length ≤ R := by unfold R roundingRoom; omega
  have ie : i ≤ R := by unfold R roundingRoom; omega
  have a := RoundingBounds.input ae be h (iterations qs n p)
  exact (a.process I Prod.fst (fun e => residual g bs e.1) R (residualWork j m) i).mono
    (Nat.add_le_add (iteration_le len n p) (Nat.mul_le_mul_right _ ie))

def residualBits (m b : Nat) := b+(b+1)*m+1

theorem flow_rate (hi : I.vertices.length ≤ n) (len : qs.length ≤ k)
    (sz : bs.length ≤ m) (h : ∀ r ∈ bs, Size b r.weight) (cost : ∀ e, Size b (g e))
    (p j i : Nat) (le : i ≤ 2*(bs.length + (fractionalRun I g j m bs qs n p).out.length)+1) :
    let z := afterMoves I g bs qs n k p j m i
    ∀ d, direction (wiring I z.top Prod.fst) z.es z.w = some d →
      Size (rateBits (roundingRoom n k p m) (b + residualBits m b))
        (rate Prod.fst (fun e => residual g bs e.1) z.es z.bs z.w d) := by
  intro z d dir
  exact (flow_rounding hi len sz h g p j i le).rate I Prod.fst
    (f := fun e => residual g bs e.1) (fun e => residual_size cost h sz e.1) dir

end Orienteering.Bits
