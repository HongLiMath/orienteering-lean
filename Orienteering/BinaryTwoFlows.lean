import Orienteering.BinaryFractionalStart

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
variable {π : Fraction × Fraction} {θ : Rat × Rat}
    {entries : List (Evaluation.Request V)} {js : List Forest.InputJob}
    {η : Rat}

def startBoth (T : Tables V) (k b c l n j : Nat) (flags : List V) (R : ZoneTable V)
    (p : Fraction) (qs : List (V × V)) (π : Fraction × Fraction) :=
  let a := start T k b c l n j flags R π.1 p qs
  let d := start T k b c l n j flags R π.2 p qs
  (⟨(a.out,d.out),a.work+d.work+6⟩ : Eval _)

def twoCost (k b c N l n j : Nat) :=
  let d := startCost k b c N l n j
  d+d+6

def Both (k b c l n j i : Nat) (I : Instance V) (A : V → Bool)
    (Z : Zone V) (L : Rat) (qs : List (V × V))
    (z : Started V × Started V) (θ : Rat × Rat) :=
  AtStart k b c l n j i I A Z θ.1 L qs z.1 ∧
  AtStart k b c l n j i I A Z θ.2 L qs z.2

theorem two_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (f : Flags k flags A) (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j i : Nat) :
    let z := startBoth T k b c l n j flags R p qs π
    Both k b c l n j i I A Z L qs z.out θ ∧
    z.work ≤ twoCost k b c I.vertices.length l n j := by
  obtain ⟨v,c₀⟩ := start_spec h a u f d.1 pos e sz j i
  obtain ⟨y,c₁⟩ := start_spec h a u f d.2 (Rat.le_trans pos ord) e sz j i
  exact ⟨⟨v,y⟩,Nat.add_le_add_right (Nat.add_le_add c₀ c₁) 6⟩

theorem pair_sign (mem : θ ∈ (Evaluation.pricePairs entries L η m).out) :
    0 ≤ θ.1 ∧ θ.1 ≤ θ.2 := by
  obtain ⟨x,y⟩ := θ
  simp only [Evaluation.pricePairs,Discount.Carve.Band.Boundary.Whole.Sweep.Metered.Fields.table_eq]
    at mem
  have g := Param.ordered_gap (Param.top_nonnegative _ _) (Param.neighbor_pair.mp mem)
  exact ⟨g.low,g.order⟩

end Flow

end Orienteering.Binary
