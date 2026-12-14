import Orienteering.BinaryListed

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


variable [DecidableEq V]

def listed (k : Nat) (a t : V) (g : DP.Graph V) :=
  let d := load k g
  let z := run k d.out
  let w := extract k a t z.out
  (⟨w.out,d.work+z.work+w.work+6⟩ : Eval _)

def listedCost (k n : Nat) :=
  loadCost k n + runCost k n + ((n+1)*extractRate k n+1) + 6

theorem listed_spec (h : Limits k n g) (s t : V) :
    (listed k s t g).out = DP.listed s t g ∧
    (listed k s t g).work ≤ listedCost k n ∧ (listed k s t g).out.length ≤ n+1 := by
  have len : ∀ p ∈ DP.sinkRows g, p.path.length ≤ n*n := by
    intro p m
    obtain ⟨j,_,u⟩ := List.mem_filterMap.mp m
    have l := DP.stored_path_size g g.edges p (DP.choose_sound _ _ _ u).1
    exact Nat.le_trans l (Nat.le_trans (Program.path_payload h.room.emit)
      (Nat.mul_le_mul_right _ h.room.length))
  have u := run_correct h.load h.entries
  obtain ⟨eq,w⟩ := extract_spec k s t u len
  have r := run_work h.room h.load h.entries
  have l := Nat.le_trans (DP.sink_size g) (Nat.succ_le_succ h.room.cap)
  have c := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
  refine ⟨eq,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h.load_work r) c) _,?_⟩
  simp only [listed,eq,List.length_map,l]

def batch (k : Nat) (s t : V) : List (DP.Graph V) → Eval (List (List V))
  | [] => ⟨[],1⟩
  | g::gs =>
    let x := listed k s t g
    let y := batch k s t gs
    ⟨x.out++y.out,x.work+y.work+4*(x.out.length+1)⟩

def batchCost (k n m : Nat) := m*(listedCost k n + 4*(n+2))+1

theorem batch_spec {gs : List (DP.Graph V)} (l : ∀ g ∈ gs, Limits k n g) (s t : V) :
    (batch k s t gs).out = (DP.Packed.prepared s t gs).out ∧
    (batch k s t gs).work ≤ batchCost k n gs.length ∧
    (batch k s t gs).out.length ≤ gs.length*(n+1) := by
  rw [(DP.Packed.prepared_eq ..).1]
  induction gs with
  | nil => simp [batch,batchCost]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    obtain ⟨e,w,r⟩ := ih b
    obtain ⟨i,u,v⟩ := listed_spec a s t
    refine ⟨?_,?_,?_⟩
    · simp only [batch,i,e,List.flatMap_cons]
    · simp only [batch,List.length_cons,batchCost,Nat.succ_mul gs.length]
      unfold batchCost at w
      omega
    · simp only [batch,List.length_append,List.length_cons,Nat.succ_mul gs.length]
      omega

end Orienteering.Binary
