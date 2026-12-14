import Orienteering.BinaryFractionalPoly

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

structure Started (V : Type) where
  record : Journal V
  data : TablesForFlow V
  arcs : List (V × V)

def start (T : Tables V) (k b c l n j : Nat) (flags : List V) (R : ZoneTable V)
    (q p : Fraction) (qs : List (V × V)) :=
  let w := Forest.capacity k 0 b (3*k)
  let N := T.vertices.length
  let r := inputWidth k w c N l n j
  let a := opening T k b c l n j flags R q p qs
  let d := fractional T a.out.2 k r (Evaluation.frameRoom N) n l j qs
  (⟨Started.mk a.out.1 a.out.2 d.out,a.work+d.work+6⟩ : Eval _)

def startCost (k b c N l n j : Nat) :=
  let w := Forest.capacity k 0 b (3*k)
  let r := inputWidth k w c N l n j
  openingCost k b c N l n j+fractionalCost k r (Evaluation.frameRoom N) n l j+6

def AtStart (k b c l n j i : Nat) (I : Instance V) (A : V → Bool)
    (Z : Zone V) (lam L : Rat) (qs : List (V × V)) (y : Started V) :=
  let N := I.vertices.length
  let m := Evaluation.frameRoom N
  let w := Forest.capacity k 0 b (3*k)
  let r := inputWidth k w c N l n j
  let bs := zoneBlocks I A lam Z qs i
  let g := zoneCost I Z qs n j L bs
  DescribesRun I w y.record (Meter.evaluate I A lam).out ∧
    Prepared k r m y.data g bs ∧
    y.arcs = (Evaluation.fractionalRun I g (Evaluation.blockVisit N i) m bs qs n j).out ∧
    y.arcs.length ≤ Evaluation.responseSize n l j

theorem start_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (f : Flags k flags A) (d : Holds b q lam) (pos : 0 ≤ lam)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j i : Nat) :
    let z := start T k b c l n j flags R q p qs
    AtStart k b c l n j i I A Z lam L qs z.out ∧
    z.work ≤ startCost k b c I.vertices.length l n j := by
  obtain ⟨r,t,w⟩ := opening_spec h a u f d pos e n j i
  obtain ⟨eq,v,x⟩ := t.fractional_spec h sz e j (Evaluation.blockVisit I.vertices.length i)
  simp only [start,h.vertices]
  exact ⟨⟨r,t,eq,x⟩,Nat.add_le_add_right (Nat.add_le_add w v) _⟩

end Flow

end Orienteering.Binary
