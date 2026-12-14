import Orienteering.BinaryCrossCharge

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

def base (F : Fees V) (k b l : Nat) (p : Fraction) (e : V × V) :=
  let v := lookup k e F.costs
  let u := rmul (l+b+1) p v.out
  (⟨u.out,v.work+u.work+4⟩ : Eval _)

def baseCost (k b l : Nat) := readCost k+mulCost (l+b+1)+4

theorem base_spec (a : Costs k b F g₀) (u : Holds l p K) (e : V × V) :
    Holds (l+b) (base F k b l p e).out (K*g₀ e) ∧
    (base F k b l p e).work ≤ baseCost k b l := by
  simp only [base,baseCost]
  exact ⟨u.mul (a.holds e) (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add (a.get e) (rmul_work ..)) _⟩

def quote (F : Fees V) (k b c l m : Nat) (p : Fraction) (cs : List (Price V)) (e : V × V) :=
  let a := base F k b l p e
  let d := total ((b+(c+l+1)+1)*m) (reduction k b c l p e) cs
  let r := radd (tollBits m b c l+1) a.out d.out
  (⟨r.out,a.work+d.work+r.work+6⟩ : Eval _)

def quoteCost (k b c l m : Nat) :=
  baseCost k b l+sumCost ((b+(c+l+1)+1)*m) m (reductionCost k b c l)+
    addCost (tollBits m b c l+1)+6

theorem quote_spec (a : Costs k b F g₀) (u : Holds l p K)
    (d : Paired (Tagged k b c) cs ps) (h : ps.length ≤ m) (e : V × V) :
    Holds (tollBits m b c l) (quote F k b c l m p cs e).out (Discount.toll g₀ K ps e) ∧
    (quote F k b c l m p cs e).work ≤ quoteCost k b c l m := by
  obtain ⟨v,r⟩ := base_spec a u e
  obtain ⟨x,t⟩ := sum_spec (read := reduction k b c l p e)
    (value := fun s => s.1.weight*(s.2-K)*Discount.crosses s.1 e)
    d (fun _ _ z => reduction_spec u e z) h
  simp only [quote,quoteCost,Discount.toll,tollBits]
  exact ⟨v.add x (Nat.le_refl _),Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add r t) (radd_work ..)) _⟩

end Flow

end Orienteering.Binary
