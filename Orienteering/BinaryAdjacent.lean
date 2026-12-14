import Orienteering.BinaryZonePaths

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

def zone (T : Tables V) (k b c l n j : Nat) (flags : List V) (R : ZoneTable V)
    (q p : Fraction) (qs : List (V × V)) :=
  let a := start T k b c l n j flags R q p qs
  let z := conclude T k b c l n j qs a.out
  (⟨z.out,a.work+z.work+4⟩ : Eval _)

def zoneCostBound (k b c N l n j : Nat) :=
  startCost k b c N l n j+concludeCost k b c N l n j+4

theorem zone_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (f : Flags k flags A) (d : Holds b q lam) (pos : 0 ≤ lam)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j : Nat) :
    let y := zone T k b c l n j flags R q p qs
    Solves k b n j I A Z lam L qs y.out ∧
      y.work ≤ zoneCostBound k b c I.vertices.length l n j := by
  obtain ⟨s,t⟩ := start_spec h a u f d pos e sz j 0
  obtain ⟨r,z⟩ := s.conclude_spec h pos e sz
  exact ⟨r,Nat.add_le_add_right (Nat.add_le_add t z) _⟩

structure Adjacent (V : Type) where
  prices : Fraction × Fraction
  left : Routed V
  right : Routed V

def endpoints (T : Tables V) (k b c l n j : Nat) (flags : List V) (R : ZoneTable V)
    (p : Fraction) (qs : List (V × V)) (π : Fraction × Fraction) :=
  let a := zone T k b c l n j flags R π.1 p qs
  let z := zone T k b c l n j flags R π.2 p qs
  (⟨Adjacent.mk π a.out z.out,a.work+z.work+6⟩ : Eval _)

def endpointsCost (k b c N l n j : Nat) :=
  let d := zoneCostBound k b c N l n j
  d+d+6

def Endpoints (k b n j : Nat) (I : Instance V) (A : V → Bool)
    (Z : Zone V) (L : Rat) (qs : List (V × V))
    (z : Adjacent V) (θ : Rat × Rat) :=
  Forest.Two b z.prices θ ∧ Solves k b n j I A Z θ.1 L qs z.left ∧
    Solves k b n j I A Z θ.2 L qs z.right

theorem endpoints_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (f : Flags k flags A) (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j : Nat) :
    let z := endpoints T k b c l n j flags R p qs π
    Endpoints k b n j I A Z L qs z.out θ ∧
    z.work ≤ endpointsCost k b c I.vertices.length l n j := by
  obtain ⟨v,c₀⟩ := zone_spec h a u f d.1 pos e sz j
  obtain ⟨y,c₁⟩ := zone_spec h a u f d.2 (Rat.le_trans pos ord) e sz j
  exact ⟨⟨d,v,y⟩,Nat.add_le_add_right (Nat.add_le_add c₀ c₁) 6⟩
end Flow

end Orienteering.Binary
