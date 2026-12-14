import Orienteering.BandGenerateCost

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

variable [DecidableEq V] {Z : Zone V}

/-- Materialize the permanent flags in vertex-table order. -/
def occurs (z : V) : Pairs V → Result Bool
  | [] => ⟨false,1⟩
  | e::ds =>
    let r := occurs z ds
    ⟨decide (z = e.1 ∨ z = e.2) || r.out,r.work+6⟩

theorem occurs_eq (z : V) (ds : Pairs V) :
    (occurs z ds).out = ds.any (fun e => decide (z = e.1 ∨ z = e.2)) ∧
    (occurs z ds).work = ds.length*6 + 1 := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons e ds ih =>
    simp only [occurs,ih.1,ih.2,List.any_cons,List.length_cons,Nat.add_mul,true_and]

def flag (x y u v : V) (ds : Pairs V) (z : V) : Result Bool :=
  let p := occurs z ds
  ⟨decide (z ∈ [x,y,u,v]) || p.out,p.work+12⟩

def flags (I : Instance V) (x y u v : V) (ds : Pairs V) :=
  walk (flag x y u v ds) I.vertices

theorem flags_eq (I : Instance V) (x y u v : V) (ds : Pairs V) :
    (flags I x y u v ds).out = I.vertices.map (mark x y u v ds) := by
  simp only [flags,walk_out,flag,(occurs_eq ..).1]
  rfl

/-- The two zones have fixed formulas for each endpoint. Allow
recomputing the vertex count for each call to the radius test.
This charge is used only for the disk and the two-boundary zone. -/
def check (n : Nat) (Z : Zone V) : Pairs V → Result Bool
  | [] => ⟨true,1⟩
  | e::ds =>
    let r := check n Z ds
    ⟨Z.inside e && r.out,r.work + (8*n+256)⟩

omit [DecidableEq V] in
theorem check_eq (n : Nat) (Z : Zone V) (ds : Pairs V) :
    (check n Z ds).out = ds.all Z.inside ∧
    (check n Z ds).work = ds.length*(8*n+256)+1 := by
  induction ds with
  | nil => simp [check]
  | cons e ds ih =>
    simp only [check,ih.1,ih.2,List.all_cons,List.length_cons,Nat.add_mul,Nat.one_mul,true_and]
    omega

def inspect (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V)
    (ds : Pairs V) : Result (List Bool × Bool) :=
  let a := flags I x y u v ds
  let b := check I.vertices.length (zone (mark x y u v ds)) ds
  ⟨(a.out,b.out),a.work+b.work+I.vertices.length+4⟩

theorem inspect_eq (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V)
    (ds : Pairs V) :
    let A := mark x y u v ds
    (inspect I x y u v zone ds).out = (I.vertices.map A,ds.all (zone A).inside) := by
  simp only [inspect,flags_eq,(check_eq ..).1]

def rowCost (k n : Nat) :=
  n*((2*k+1)*6+1+12+2)+1 + ((2*k+1)*(8*n+256)+1)+n+4

theorem inspect_work (I : Instance V) (x y u v : V) (zone : (V → Bool) → Zone V)
    (m : ds ∈ demands I u v k) :
    (inspect I x y u v zone ds).work ≤ rowCost k I.vertices.length := by
  have cap := demand_width m
  have p := walk_work (flag x y u v ds) I.vertices (m:=(2*k+1)*6+1+12)
    (fun w _ => by rw [flag]; simp only [(occurs_eq ..).2]; omega)
  simp only [inspect,rowCost,flags,(check_eq ..).2]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p ?_) (Nat.le_refl _)) (Nat.le_refl _)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ cap) (Nat.le_refl _)

theorem row_poly (k : Nat) : Poly (rowCost k) := by
  have p := (input.times (constant ((2*k+1)*6+1+12+2))).plus (constant 1)
  have a := ((constant (2*k+1)).times (((constant 8).times input).plus (constant 256))).plus (constant 1)
  exact ((p.plus a).plus input).plus (constant 4)

end Generate

end Orienteering.Discount.Carve.Band.Boundary
