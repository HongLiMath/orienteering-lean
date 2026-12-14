import Orienteering.BinaryBookRows

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}


theorem visit_out {X U : Type} (f : X → Eval U) (xs : List X) :
    (visit f xs).out = xs.map fun x => (f x).out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [visit,List.map_cons,ih]

def dropNew (path : List (Node V l)) : Eval (List V) :=
  ⟨path.filterMap Refine.restore,8*(path.length+1)⟩

def project (rs : List (Row (Node V l))) :=
  let u := visit dropNew (rs.map Row.path)
  (⟨u.out,u.work+8*(rs.length+1)⟩ : Eval _)

def projectCost (n m : Nat) :=
  visitCost (Program.columns n+1) (8*(pathSize (m+2) n+1)) + 8*(Program.columns n+1+1)

omit [DecidableEq V] in
theorem project_spec {L : DP.Labels (Node V l)}
    (f : FitsSize net₀ m)
    (e : rs.map Row.path = (RouteTable.rows (subdivide I l) (.inl s) L net₀ i j n R).map DP.Entry.path) :
    (project rs).out = RouteTable.originalWalks I s L net₀ i j n R ∧
    (project rs).work ≤ projectCost n m := by
  let a := RouteTable.rows (subdivide I l) (.inl s) L net₀ i j n R
  have len : (rs.map Row.path).length ≤ Program.columns n+1 := by
    rw [e,List.length_map]
    exact RouteTable.rows_count ..
  have h : rs.length ≤ Program.columns n+1 := by simpa only [List.length_map] using len
  have cap := (f.move (subdivide I l) (.inl s) L i j).schedule n R
  have w : ∀ v ∈ rs.map Row.path, (dropNew v).work ≤ 8*(pathSize (m+2) n+1) := by
    rw [e]
    intro v t
    obtain ⟨p,r,rfl⟩ := List.mem_map.mp t
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_trans (sink_path r) cap))
  refine ⟨?_,Nat.add_le_add (visit_work w len) (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))⟩
  simp only [project,e,visit_out,List.map_map,dropNew,Function.comp_def,RouteTable.originalWalks]

end Orienteering.Binary
