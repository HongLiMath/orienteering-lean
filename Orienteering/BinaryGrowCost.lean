import Orienteering.BinaryStorage

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


def growRate (k n : Nat) := addCost (k+1)+4*(n*n+n+2)+2*n+8

theorem grow_work (k : Nat) (z : Arc V) (h : ∀ x ∈ rs, Small n x) :
    (grow k z rs).work ≤ rs.length*growRate k n+1 := by
  induction rs with
  | nil => simp [grow]
  | cons x xs ih =>
    obtain ⟨⟨a,b,c⟩,t⟩ := List.forall_mem_cons.mp h
    have l := ih t
    have f := radd_work (k+1) x.credit z.credit
    have g := (same_spec x.node z.src).2
    rw [grow,List.length_cons,Nat.succ_mul xs.length]
    unfold growRate at *
    split <;> simp only [push] <;> omega

def expandCost (k n : Nat) := slots n*growRate k n+1+4*slots n+3

theorem expand_work (k : Nat) (z : Arc V) (h : ∀ x ∈ rs, Small n x) (l : rs.length ≤ slots n) :
    (expand k z rs).work ≤ expandCost k n := by
  have a := grow_work k z h
  have b := Nat.mul_le_mul_right (growRate k n) l
  simp only [expand,expandCost]
  omega

def roundCost (k n : Nat) := expandCost k n +
  (slots n*gatherRate k n (slots n+slots n)+1)+6

theorem round_work (r : Room n g) (b : TableEntries k g)
    (sub : (e::es).Sublist g.edges) (z₀ : Edge k z e)
    (h : Paired (Matches k) rs (DP.table g es)) :
    (expand k z rs).work + (gather k (expand k z rs).out (DP.keys g)).work + 6 ≤
      roundCost k n := by
  have l : es.Sublist g.edges := (List.Sublist.cons e (List.Sublist.refl es)).trans sub
  obtain ⟨a,t⟩ := r.small l h
  have exp := expand_correct z₀ h (b.2 e es sub.subset sub.length_le)
  have len : (expand k z rs).out.length ≤ slots n + slots n := by
    rw [exp.length]
    have v := Nat.le_trans (DP.table_size g es) r.cells
    exact Nat.le_trans (DP.expansion_bound ..) (Nat.add_le_add v v)
  have u : KeyRange n (DP.keys g) := key_range r.sink r.cap
  have m := Nat.le_trans (DP.key_count g) r.cells
  exact Nat.add_le_add_right (Nat.add_le_add (expand_work _ _ t a)
    (Nat.le_trans (gather_work _ u len) (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _))) _

end Orienteering.Binary
