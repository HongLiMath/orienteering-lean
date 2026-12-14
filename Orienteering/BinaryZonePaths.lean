import Orienteering.BinaryJournalTree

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

structure Routed (V : Type) where
  record : Journal V
  paths : List (Discount.Trip V)

def conclude (T : Tables V) (k b c l n j : Nat) (qs : List (V × V)) (r : Started V) :=
  let N := T.vertices.length
  let w := Forest.capacity k 0 b (3*k)
  let t := inputWidth k w c N l n j
  let s := treeLinks r.record.periods
  let z := Rounding.pair T r.data k t (Evaluation.frameRoom N) n l j s r.arcs qs
  (⟨Routed.mk r.record z.out,z.work+6*r.record.periods.length+4*(k+1)+10⟩ : Eval _)

def concludeCost (k b c N l n j : Nat) :=
  let w := Forest.capacity k 0 b (3*k)
  let t := inputWidth k w c N l n j
  Rounding.pairCost k t (Evaluation.frameRoom N) n l j+6*(3*n)+4*(k+1)+10

def Solves (k b n j : Nat) (I : Instance V) (A : V → Bool) (Z : Zone V)
    (lam L : Rat) (qs : List (V × V)) (z : Routed V) :=
  DescribesRun I (Forest.capacity k 0 b (3*k)) z.record (Growth.run I A lam) ∧
    z.paths = Zone.route I A lam L Z qs n j

theorem AtStart.conclude_spec {r : Started V}
    (s : AtStart k b c l n j i I A Z lam L qs r) (u : Data k T I B)
    (pos : 0 ≤ lam) (len : qs.length ≤ l) (sz : I.vertices.length ≤ n) :
    let y := conclude T k b c l n j qs r
    Solves k b n j I A Z lam L qs y.out ∧
      y.work ≤ concludeCost k b c I.vertices.length l n j := by
  obtain ⟨d,a,e,h⟩ := s
  obtain ⟨eq,tr,num⟩ := tree_spec d pos sz
  let g := (Meter.evaluate I A lam).out
  let tree : Param.Wood V := ⟨g.last.rep,Growth.edges g⟩
  obtain ⟨v,z⟩ := Rounding.pair_spec (tree:=tree) u a tr len e h
  simp only [conclude,concludeCost,u.vertices,eq,Solves]
  refine ⟨⟨by rw [Meter.evaluate_eq] at d; exact d,?_⟩,Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add z (Nat.mul_le_mul_left _ num)) _) _⟩
  rw [← Evaluation.zone_eq I A lam L Z qs n l j i]
  exact v
end Flow

end Orienteering.Binary
