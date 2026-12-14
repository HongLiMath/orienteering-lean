import Orienteering.BinaryChoosePath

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
open Discount.Recovery (Table)
variable {price : V × V → Eval Fraction} {paths : List (List (V × V))}
    {col : Table V} {target src : V}

def readPath (k : Nat) (t : Table V) (v : V) :=
  let a := Discount.Recovery.get v t
  (⟨a.out,a.work*(k+1)+2⟩ : Eval _)

def readPathCost (k : Nat) := (3*k+1)*(k+1)+2

def Column (I : Instance V) (g : V × V → Rat) (y : V) (i : Nat) (t : Table V) :=
  t = I.vertices.map fun v => (v,Discount.solveTo I g y i v)

theorem Column.read (d : Column I g₀ target i col) (l : I.vertices.length ≤ k) (v : V) :
    (readPath k col v).out = Discount.solveTo I g₀ target i v ∧
    (readPath k col v).work ≤ readPathCost k := by
  have len : col.length ≤ k := by rw [d,List.length_map]; exact l
  have e := Nat.le_trans (Discount.Recovery.get_le v col)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 len) 1)
  refine ⟨?_,Nat.add_le_add_right (Nat.mul_le_mul_right (k+1) e) 2⟩
  rw [d]
  exact Discount.Recovery.get_map (I.complete v) _

def extend (k : Nat) (col : Table V) (v u : V) :=
  let a := readPath k col u
  (⟨(v,u)::a.out,a.work+4⟩ : Eval _)

def candidates (k : Nat) (vs : List V) (col : Table V) (v : V) :=
  visit (extend k col v) vs

def candidateCost (k : Nat) := visitCost k (readPathCost k+4)

theorem Column.candidates_spec (d : Column I g₀ target i col) (l : I.vertices.length ≤ k)
    (v : V) :
    (candidates k I.vertices col v).out =
      Discount.options I (Discount.solveTo I g₀ target i) v ∧
    (candidates k I.vertices col v).work ≤ candidateCost k := by
  refine ⟨?_,visit_work (fun x _ => Nat.add_le_add_right (d.read l x).2 4) l⟩
  simp only [candidates,visit_out,extend,Discount.options,(d.read l _).1]

def solveRow (k b n : Nat) (price : V × V → Eval Fraction)
    (vs : List V) (col : Table V) (v : V) :=
  let z := readPath k col v
  let a := candidates k vs col v
  let d := choose b n price z.out a.out
  (⟨(v,d.out),z.work+a.work+d.work+6⟩ : Eval _)

def solveRowCost (k b c n : Nat) :=
  readPathCost k+candidateCost k+chooseCost b c n k+6

theorem Column.solve_row (d : Column I g₀ target i col) (l : I.vertices.length ≤ k)
    (a : ArcEval b c price g₀) (le : i < n) (v : V) :
    let z := solveRow k b n price I.vertices col v
    z.out = (v,Discount.solveTo I g₀ target (i+1) v) ∧ z.work ≤ solveRowCost k b c n := by
  let prev := Discount.solveTo I g₀ target i
  have sz (u : V) : (prev u).length ≤ n :=
    Nat.le_trans (Discount.solve_spec ..).2 le
  have lens : ∀ p ∈ Discount.options I prev v, p.length ≤ n+1 := by
    intro p m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact Nat.succ_le_succ (sz x)
  have count : (Discount.options I prev v).length ≤ k := by
    rw [Discount.options,List.length_map]; exact l
  obtain ⟨t,h⟩ := d.read l v
  obtain ⟨s,w⟩ := d.candidates_spec l v
  obtain ⟨r,pay⟩ := choose_spec a (Nat.le_succ_of_le (sz v)) lens count
  simp only [solveRow,t,s]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h w) pay) 6⟩
  rw [Discount.solveTo,Growth.column_eq]
  exact congrArg (Prod.mk v) r

end Flow

end Orienteering.Binary
