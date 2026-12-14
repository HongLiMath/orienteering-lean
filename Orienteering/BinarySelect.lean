import Orienteering.BinaryPrefer

namespace Orienteering.Binary

open Bits
variable {V X : Type} {I : Instance V} {N H k n b j : Nat} {B : Rat}
  {a s t : V} {xs ys : List V} {ps : List (List V)}

variable [DecidableEq V] {T : Tables V}


def select (T : Tables V) (k : Nat) (s t : V) : List (List V) → Eval (List V)
  | [] => ⟨[],1⟩
  | p::ps =>
    let z := select T k s t ps
    let test := prefer T k s t p z.out
    ⟨if test.out then p else z.out, z.work+test.work+6⟩

def selectCost (k m : Nat) := m*(preferCost k+6)+1

theorem Data.select_spec (h : Data k T I B) (s t : V)
    (le : ∀ p ∈ ps, p.length ≤ k+1) :
    (select T k s t ps).out = (DP.Packed.winner I s t B ps).out ∧
    (select T k s t ps).work ≤ selectCost k ps.length := by
  induction ps with
  | nil => simp [select,DP.Packed.winner,selectCost]
  | cons p ps ih =>
    obtain ⟨l,w⟩ := List.forall_mem_cons.mp le
    obtain ⟨eq,cost⟩ := ih w
    have len := Bits.winner_length I s t B ps w
    constructor
    · simp only [select,DP.Packed.winner,h.prefer_iff s t l,eq]
    · have f := h.prefer_work s t l len
      simp only [select,eq,selectCost,List.length_cons,Nat.succ_mul ps.length]
      unfold selectCost at cost
      omega

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation

theorem play_count (I : Instance V) (src : Source V) (s t : V) (us : List V) :
    (play I src s t us).out.length ≤ (play I src s t us).work := by
  induction us with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    let z := (DP.Packed.prepared s v (Evaluation.generate I src s v).out).out.length +
      (DP.Packed.prepared v t (Evaluation.generate I src v t).out).out.length
    have q : z ≤ z*(I.vertices.length+8) := Nat.le_mul_of_pos_right _ (by omega)
    unfold z at q
    simp only [play,List.length_append,List.length_map]
    omega

def finalists (I : Instance V) (s t : V) :=
  (play I (produce Calibration.choice I) s t (pivots I s t)).out

theorem finalist_count (I : Instance V) (s t : V) (B : Rat) :
    (finalists I s t).length ≤ (approximate I s t B).work :=
  by
    simp only [approximate,executeAll,pay,finalists]
    have u := play_count I (produce Calibration.choice I) s t (pivots I s t)
    omega

theorem Data.finalists (h : Data k T I B) (s t : V) :
    (select T k s t (Binary.finalists I s t)).out = (approximate I s t B).out ∧
    (select T k s t (Binary.finalists I s t)).work ≤ selectCost k (approximate I s t B).work := by
  have l : ∀ p ∈ Binary.finalists I s t, p.length ≤ k+1 := fun _ m =>
    Nat.le_trans (play_length I _ _ _ _ m) (Nat.succ_le_succ h.size)
  obtain ⟨eq,c⟩ := h.select_spec s t l
  exact ⟨eq,Nat.le_trans c (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (finalist_count I s t B)) _)⟩

end Orienteering.Binary
