import Orienteering.BinaryDirect

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}

variable [DecidableEq V]

def solveBoard (k : Nat) (a t : V) (d : Board V) :=
  let z := run k d
  let w := extract k a t z.out
  (⟨w.out,z.work+w.work+6⟩ : Eval _)

theorem solveBoard_spec {d : Board V} (c : Copy k d g) (h : Limits k n g) (s t : V) :
    (solveBoard k s t d).out = DP.listed s t g ∧
    (solveBoard k s t d).work ≤ listedCost k n ∧ (solveBoard k s t d).out.length ≤ n+1 := by
  have len : ∀ p ∈ DP.sinkRows g, p.path.length ≤ n*n := by
    intro p m
    obtain ⟨j,_,u⟩ := List.mem_filterMap.mp m
    have l := DP.stored_path_size g g.edges p (DP.choose_sound _ _ _ u).1
    exact Nat.le_trans l (Nat.le_trans (Program.path_payload h.room.emit)
      (Nat.mul_le_mul_right _ h.room.length))
  have u := run_correct c h.entries
  obtain ⟨eq,w⟩ := extract_spec k s t u len
  have r := run_work h.room c h.entries
  have l := Nat.le_trans (DP.sink_size g) (Nat.succ_le_succ h.room.cap)
  have time := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
  refine ⟨eq,Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans r (Nat.le_add_left ..)) time) _,?_⟩
  simp only [solveBoard,eq,List.length_map,l]

def solveAll (k : Nat) (s t : V) : List (Board V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | g::gs =>
    let x := solveBoard k s t g
    let y := solveAll k s t gs
    ⟨x.out++y.out,x.work+y.work+4*(x.out.length+1)⟩

theorem solveAll_spec {gs : List (DP.Graph V)} {ds : List (Board V)}
    (c : Paired (Copy k) ds gs) (l : ∀ g ∈ gs, Limits k n g) (s t : V) :
    (solveAll k s t ds).out = (DP.Packed.prepared s t gs).out ∧
    (solveAll k s t ds).work ≤ batchCost k n gs.length ∧
    (solveAll k s t ds).out.length ≤ gs.length*(n+1) := by
  rw [(DP.Packed.prepared_eq ..).1]
  induction c with
  | nil => simp [solveAll,batchCost]
  | @cons d g ds gs h _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    obtain ⟨e,w,r⟩ := ih b
    obtain ⟨i,u,v⟩ := solveBoard_spec h a s t
    refine ⟨?_,?_,?_⟩
    · simp only [solveAll,i,e,List.flatMap_cons]
    · simp only [solveAll,List.length_cons,batchCost,Nat.succ_mul gs.length]
      unfold batchCost at w
      omega
    · simp only [solveAll,List.length_append,List.length_cons,Nat.succ_mul gs.length]
      omega


end Orienteering.Binary
