import Orienteering.BitsProcessing
import Orienteering.BandAxisCostedFlow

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

def ceilingBound (n k p : Nat) := p*((k*(n+1)+2)*(k*(n+1)+2))

omit [DecidableEq V] in
theorem rate_le (len : qs.length ≤ k) (n p : Nat) :
    ceilingRate qs n p ≤ ceilingBound n k p := by
  have w := Nat.add_le_add_right (Nat.mul_le_mul_right (n+1) len) 2
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul w w)

omit [DecidableEq V] in
theorem iteration_le (len : qs.length ≤ k) (n p : Nat) :
    iterations qs n p ≤ Fraction.count n k p :=
  Nat.mul_le_mul_left p (rate_le len n p)

def priceCap (n k p : Nat) :=
  updateBits (ceilingBound n k p) n k (Fraction.count n k p)

theorem flow_prices (I : Instance V) (g : V × V → Rat) (n p j : Nat)
    (l : bs.length ≤ m) (h : ∀ q ∈ bs, Size b q.weight) (len : qs.length ≤ k)
    (i : Nat) (le : i ≤ iterations qs n p) :
    PriceBounds m b (priceCap n k p)
      (pricesAt I g qs n j m (ceilingRate qs n p) (initial bs) i) := by
  apply (price_prefix I g qs n j p l h le).mono
  exact Nat.mul_le_mul (iteration_le len n p)
    (Nat.add_le_add_right (Nat.add_le_add (rate_le len n p)
      (Nat.mul_le_mul_right (n+1) len)) 3)

def flowPriceBits (b n k p m : Nat) :=
  tollBits m b (priceCap n k p) (ceilingBound n k p)

theorem flow_path (I : Instance V) (n p j : Nat) (cost : ∀ e, Size b (g e))
    (l : bs.length ≤ m) (h : ∀ q ∈ bs, Size b q.weight) (len : qs.length ≤ k)
    (i : Nat) (le : i ≤ iterations qs n p) (path : us.length ≤ n+1) :
    let K := (ceilingRate qs n p : Rat)
    let ps := pricesAt I g qs n j m K (initial bs) i
    Size ((flowPriceBits b n k p m+1)*(n+1))
      (total (fun e => (Fraction.quote g j K e ps).out) us) :=
  (flow_prices I g n p j l h len i le).path (Size.index (rate_le len n p)) cost j path

end Orienteering.Bits
