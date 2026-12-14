import Orienteering.BinaryAdjacent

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

def routesOnGrid (js : List Forest.InputJob) (T : Tables V) (k m l n j : Nat)
    (flags : List V) (R : ZoneTable V) (p q : Fraction) (qs : List (V × V)) :=
  let a := Forest.pricePairs k js p q m
  let d := visit (endpoints T k (Forest.gridWidth k) k l n j flags R p qs) a.out
  (⟨d.out,a.work+d.work+6⟩ : Eval _)

def routesGridCost (k N l n j : Nat) :=
  Forest.pairsCost k+visitCost (Param.gridCount k)
    (endpointsCost k (Forest.gridWidth k) k N l n j)+6

theorem routes_grid (jobs : Forest.HasJobs k js (entries.map fun u => u.asQuery.task))
    (v : Holds k p L) (s : Holds k q η) (ticks : m ≤ k) (cnt : entries.length ≤ k)
    (h : Data k T I B) (a : RegionData k R Z) (f : Flags k flags A)
    (e : qs.length ≤ l) (sz : I.vertices.length ≤ n) (j : Nat) :
    let z := routesOnGrid js T k m l n j flags R p q qs
    Paired (Endpoints k (Forest.gridWidth k) n j I A Z L qs) z.out
      (Evaluation.pricePairs entries L η m).out ∧
    z.work ≤ routesGridCost k I.vertices.length l n j := by
  obtain ⟨d,c,len⟩ := jobs.request_pairs v s ticks cnt
  have spec := visit_mem
    (f := endpoints T k (Forest.gridWidth k) k l n j flags R p qs)
    (Q := Endpoints k (Forest.gridWidth k) n j I A Z L qs)
    d len (fun _ _ mem x => endpoints_spec h a v f x (pair_sign mem).1 (pair_sign mem).2 e sz j)
  exact ⟨spec.1,Nat.add_le_add_right (Nat.add_le_add c spec.2) _⟩

end Flow

end Orienteering.Binary
