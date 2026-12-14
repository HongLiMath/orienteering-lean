import Orienteering.BinaryFlowRounds

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {K : Rat} {ps : Discount.Prices V} {st : Block V × Rat}
variable {cs ds : List (Price V)} {pr : Price V}
open Discount (iterations ceilingRate)
variable {t₀ i₀ : Nat}

def countCost (n H i : Nat) :=
  let w := H*(n+1)+2
  let l := w*w
  let r := i*l
  8*unaryCost (n+H+i+w+l+r+i*r+1)

def fractional (T : Tables V) (Y : TablesForFlow V) (k b m n H i : Nat)
    (qs : List (V × V)) :=
  let l := ceilingBound n H i
  let c := priceCap n H i
  let p := input l (ceilingRate qs n i)
  let x := initial Y.blocks
  let z := rounds T.vertices Y.fees k b c l m n H p qs x.out (iterations qs n i)
  (⟨z.out,x.work+z.work+countCost n H i+12⟩ : Eval _)

def fractionalCost (k b m n H i : Nat) :=
  let l := ceilingBound n H i
  let c := priceCap n H i
  let u := Discount.Recovery.Fraction.count n H i
  (6*m+2)+roundsCost k b c l m n H u+countCost n H i+12

theorem Prepared.fractional_spec (a : Prepared k b m Y g₀ bs) (h : Data k T I B)
    (sz : I.vertices.length ≤ n) (len : qs.length ≤ H) (i j : Nat) :
    let z := fractional T Y k b m n H i qs
    z.out = (Evaluation.fractionalRun I g₀ j m bs qs n i).out ∧
    z.work ≤ fractionalCost k b m n H i ∧ z.out.length ≤ Evaluation.responseSize n H i := by
  obtain ⟨d,c⟩ := initial_spec a.blocks a.count
  let U := iterations qs n i
  let K := (ceilingRate qs n i : Rat)
  let l := ceilingBound n H i
  let v := priceCap n H i
  have u : Holds l (input l K) K := Holds.of_input (Size.index (rate_le len n i))
  have lim : ∀ t ≤ U, PriceBounds m b v
      (pricesAt I g₀ qs n j m K (Discount.initial bs) t) :=
    flow_prices I g₀ n i j a.count a.raw.weight len
  obtain ⟨z,w⟩ := rounds_spec (i := 0) (t₀ := U) a.edges u h.size len lim d
    (by rw [Nat.zero_add]; exact Nat.le_refl _)
  have r : roundsCost k b v l m n H U ≤
      roundsCost k b v l m n H (Discount.Recovery.Fraction.count n H i) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (iteration_le len n i)) 1
  have sl := (Evaluation.fraction_spec I g₀ j i sz len a.count).2
  simp only [fractional,h.vertices]
  refine ⟨z,Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add c (Nat.le_trans w r)) _) _,?_⟩
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length z)) sl

end Flow

end Orienteering.Binary
