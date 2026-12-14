import Orienteering.PackedLabels

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

open Program

theorem mono_limit {p q : Nat} (h : p ≤ q) (n : Nat) : limit n p ≤ limit n q := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (Nat.mul_le_mul_left 10 h)
  apply Nat.add_le_add _ h
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _)
    (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add h h)) _)) _)

theorem mono_schema {p q e f j k : Nat} (h : p ≤ q) (l : e ≤ f) (r : j ≤ k) (n : Nat) :
    schema n p e j ≤ schema n q f k :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul l (mono_limit h n)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul r (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)) _))
    (Nat.mul_le_mul_left _ r)) _

def perGraph (N n m : Nat) :=
  schema N (cellBound n m) (passBound n m) (columns n+1) +
  passBound n m*N*(N+6)+(columns n+1)+4

theorem single (I : Instance V) (D : Builder V) (hn : Grid.size I ≤ n)
    (sz : Counts I D m) (ne : a ≠ b) (hg : g ∈ family I D n a b) :
    let t := run a b (normalize a b g)
    t.work + t.out.length + 4 ≤ perGraph I.vertices.length n m := by
  intro t
  obtain ⟨sink,es⟩ := dimensions_of_counts I D hn sz ne hg
  have k := Nat.add_le_add_right ((sizes I D n hn a b ne).2 g hg) 1
  have u : cells g ≤ cellBound n m := Nat.mul_le_mul (Nat.add_le_add_right sink _) k
  have w := run_le I a b (normalize a b g)
  have le : (normalize a b g).edges.length ≤ passBound n m := by
    simp only [normalize,List.length_map]
    exact es
  have bound := Nat.le_trans w (Nat.add_le_add
    (mono_schema (p:=cells (normalize a b g)) u le k I.vertices.length)
    (Nat.mul_le_mul_right _ (Nat.le_trans (payload_bound I a b g.edges)
      (Nat.mul_le_mul_right _ es))))
  have len : t.out.length ≤ columns n+1 := by
    unfold t
    rw [run_same,listed,List.length_map]
    exact Nat.le_trans (sink_size g) k
  exact Nat.add_le_add_right (Nat.add_le_add bound len) _

theorem many (I : Instance V) (D : Builder V) (hn : Grid.size I ≤ n)
    (sz : Counts I D m) (ne : a ≠ b) :
    (preprocessed a b (family I D n a b)).work ≤
      1+graphCount I.vertices.length*perGraph I.vertices.length n m := by
  have sub (gs : List (Graph V)) (mem : gs ⊆ family I D n a b) :
      (preprocessed a b gs).work ≤ 1+gs.length*perGraph I.vertices.length n m := by
    induction gs with
    | nil => simp [preprocessed,batch]
    | cons g gs ih =>
      have w := single I D hn sz ne (mem (.head _))
      specialize ih (fun {_} h => mem (.tail _ h))
      simp only [preprocessed,List.map_cons,batch,List.length_cons,Nat.succ_mul] at ih w ⊢
      omega
  exact Nat.le_trans (sub _ (fun {_} h => h))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (sizes I D n hn a b ne).1) _)

end Orienteering.DP.Packed
