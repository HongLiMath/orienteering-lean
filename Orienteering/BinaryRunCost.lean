import Orienteering.BinaryGrowCost

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


theorem table_work {a : Fraction} (r : Room n g) (p : Represents a g.initial)
    (b : TableEntries k g) (h : Paired (Edge k) zs es) (sub : es.Sublist g.edges) :
    (table k a (DP.keys g) zs).work ≤ es.length*roundCost k n+4 := by
  induction h with
  | nil => simp [table]
  | @cons z e zs es u h ih =>
    have l : es.Sublist g.edges := (List.Sublist.cons e (List.Sublist.refl es)).trans sub
    have f := ih l
    have w := round_work r b sub u (table_correct p b h l)
    simp only [table,List.length_cons,Nat.succ_mul es.length]
    omega

def runCost (k n : Nat) :=
  n*roundCost k n+4 + ((n+1)*gatherRate k n (slots n)+1) + boardCost n n + 8

theorem run_work {d : Board V} (r : Room n g) (h : Copy k d g) (b : TableEntries k g) :
    (run k d).work ≤ runCost k n := by
  have ident := List.Sublist.refl g.edges
  have p := table_correct h.initial b h.arcs ident
  have t := table_work r h.initial b h.arcs ident
  have a := Nat.le_trans t (Nat.add_le_add_right (Nat.mul_le_mul_right (roundCost k n) r.length) 4)
  have len := (r.small ident p).1
  have c := gather_work k (final_range r.sink r.cap) len
  have l : (finalKeys g.sink g.cap).length ≤ n+1 := by
    rw [finalKeys,List.length_map,List.length_range]
    exact Nat.succ_le_succ r.cap
  have w := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
  have v : boardCost g.sink g.cap ≤ boardCost n n := Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add r.cells r.sink) r.cap) 1)
  simp only [run,h.sink,h.cap]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a w) v) _

theorem run_paths {d : Board V} (r : Room n g) (h : Copy k d g) (b : TableEntries k g) :
    (run k d).out.map Row.path = (DP.sinkRows g).map DP.Entry.path ∧
      (run k d).work ≤ runCost k n :=
  ⟨(run_correct h b).paths,run_work r h b⟩

end Orienteering.Binary
