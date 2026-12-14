import Orienteering.RefineChoice

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops


def listBound (N : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => 1 + N * listBound N k

theorem words_size (vs : List V) (k : Nat) :
    (words vs k).length ≤ listBound vs.length k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [words,List.length_cons,listBound,Nat.add_comm 1]
    apply Nat.succ_le_succ
    apply flat_size
    intro v _
    rw [List.length_map]
    exact ih

def bound (n k N : Nat) :=
  listBound (N + N*(N*n)) (k+1) + listBound N (2*k+1)

theorem sample_count (I : Instance V) (n k : Nat) :
    (samples I n k).length + (landmarks I k).length ≤ bound n k I.vertices.length := by
  have left := words_size (all I n) (k+1)
  rw [all_length] at left
  exact Nat.add_le_add left (words_size I.vertices _)

open Poly

theorem list_poly {f : Nat → Nat} (h : Poly f) (k : Nat) : Poly fun n => listBound (f n) k := by
  induction k with
  | zero => exact constant 1
  | succ k ih => exact (constant 1).plus (h.times ih)

theorem sample_poly (n k : Nat) : Poly (bound n k) :=
  (list_poly (input.plus (input.times (input.times (constant n)))) (k+1)).plus (list_poly input (2*k+1))

def mark [DecidableEq V] (vs : List V) (z : V) := decide (z ∈ vs)

theorem Light.pins [DecidableEq V] (h : Light I n k t x xs) :
    ∃ vs ∈ samples I n k, (∀ v, mark vs v → v ∈ Sum.inl x :: expand n x xs) ∧
      ∀ (A : Node V n → Bool), (∀ z, mark vs z → A z) →
        ∀ u v, Nearby (subdivide I n) t vs u → Nearby (subdivide I n) t vs v →
          Together (subdivide I n) A t u v := by
  obtain ⟨vs,m,sub,chain,_⟩ := h
  exact ⟨vs,m,fun z k => sub.subset (by simpa [mark] using k : z ∈ vs),
    fun A inc _ _ a b => chain.near (fun z h => inc z (by simpa [mark] using h)) a b⟩

theorem Light.joins [DecidableEq V] (h : Light I n k t x xs) :
    let J := subdivide I n
    let path := Sum.inl x :: expand n x xs
    ∃ vs ∈ samples I n k, vs.Sublist path ∧ (∀ z ∈ path, Nearby J t vs z) ∧
      ∀ p A : Node V n → Bool, (∀ z ∈ vs, A z) →
      ∀ lam, 0 ≤ lam → 0 ≤ t → ∀ u v, Nearby J t vs u → Nearby J t vs v →
        (Growth.sample (muted J p) A lam t).rep u = (Growth.sample (muted J p) A lam t).rep v := by
  obtain ⟨vs,m,sub,chain,covered⟩ := h
  refine ⟨vs,m,sub,covered,?_⟩
  intro p A inc lam pn nn u v mu mv
  exact ((chain.near inc mu mv).transfer (J := muted (subdivide I n) p) rfl).merged pn nn

end Orienteering.Refine
