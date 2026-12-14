import Orienteering.BinaryBetween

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


def spaceFor (n m : Nat) := m + Program.columns n + 2*n*m

omit [DecidableEq V] in
theorem room_for (f : FitsSize net m) (n : Nat) (R : Rat) :
    Room (spaceFor n m) (Program.compile net n R) := by
  have a : m ≤ spaceFor n m :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  refine ⟨Nat.le_trans f.sink a,Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..),
    Nat.le_trans (Program.schedule_size ..)
      (Nat.le_trans (Nat.mul_le_mul_left _ f.arcs) (Nat.le_add_left ..)),?_⟩
  intro e l
  obtain ⟨u,y,_,rfl⟩ := Program.pass_mem.mp (Grid.mem_pass l)
  exact Nat.le_trans (f.paths u y) a

def innerRows (T : Tables V) (k w : Nat) (s t : V) (ps : List (Port V))
    (Z : Net V) (i j n : Nat) (p : Fraction) :=
  let u := moveNet T k w s t ps Z i j
  let d := compile w n p u.out
  let y := run w d.out
  (⟨y.out,u.work+d.work+y.work+8⟩ : Eval _)

def innerRowsCost (k w n m : Nat) :=
  moveCost k w m + Binary.compileCost w n (m+2) + runCost w (spaceFor n (m+2)) + 8

theorem Data.inner_rows (h : Data k T I B) (s t : V) (a : NetworkCopy b Z net)
    (f : FitsSize net m) (len : ps.length ≤ m) (x : i ≤ m) (y : j ≤ m)
    (l : shiftedBits k b ≤ w) (u : Holds c p R) (lim : Program.columns n+tickBits n c ≤ w)
    (d : TableEntries w (Program.compile
      (RouteTable.between I s (labels I s t ps) net i j) n R)) :
    let r := innerRows T k w s t ps Z i j n p
    r.out.map Row.path = (RouteTable.rows I s (labels I s t ps) net i j n R).map DP.Entry.path ∧
    r.work ≤ innerRowsCost k w n m := by
  obtain ⟨z,cost⟩ := h.move_spec s t a f len x y l
  have v := f.move I s (labels I s t ps) i j
  have q := compile_work z u lim v.arcs
  obtain ⟨paths,work⟩ := run_paths (room_for v n R) (compile_correct z u lim) d
  exact ⟨paths,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add cost q) work) _⟩

end Orienteering.Binary
