import Orienteering.CutNets
import Orienteering.SeriesIntact

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

theorem image_unique {U : Type} (f : V → U) (inj : ∀ x y, f x = f y → x = y)
    (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro mem
    obtain ⟨y,m,e⟩ := List.mem_map.mp mem
    exact fresh (inj y x e ▸ m)

theorem indices (n : Nat) : (List.finRange n).Nodup ∧ ∀ i, i ∈ List.finRange n := by
  induction n with
  | zero => exact ⟨by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [List.finRange_succ]
    constructor
    · rw [List.nodup_cons]
      refine ⟨?_,image_unique Fin.succ (fun i j e => by simpa [Fin.ext_iff] using e) ih.1⟩
      intro m
      obtain ⟨i,_,e⟩ := List.mem_map.mp m
      simp [Fin.ext_iff] at e
    intro i
    exact Fin.cases (.head _) (fun j => .tail _ (List.mem_map.mpr ⟨j,ih.2 j,rfl⟩)) i

def pairsOf {U : Type} (xs : List V) (ys : List U) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem pairs_mem {U : Type} {us : List U} {u : U} :
    (x,u) ∈ pairsOf xs us ↔ x ∈ xs ∧ u ∈ us := by
  simp [pairsOf]

theorem pairs_once {U : Type} {us : List U} (nd : xs.Nodup) (one : us.Nodup) :
    (pairsOf xs us).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    change ((us.map fun y => (x,y)) ++ pairsOf xs us).Nodup
    apply List.nodup_append.mpr
    refine ⟨image_unique _ (fun u v e => (Prod.mk.inj e).2) one,ih rest,?_⟩
    intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    subst b
    exact fresh (pairs_mem.mp hb).1

theorem pairs_size {U : Type} (xs : List V) (ys : List U) :
    (pairsOf xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

/-- One copy of each original vertex, and n interior vertices on each
ordered pair of vertices. The local growth problem allows distance zero. -/
abbrev Node (V : Type) (n : Nat) := Sum V (V × V × Fin n)

def all (I : Instance V) (n : Nat) : List (Node V n) :=
  I.vertices.map Sum.inl ++
    (pairsOf I.vertices (pairsOf I.vertices (List.finRange n))).map Sum.inr

theorem all_once (I : Instance V) (n : Nat) : (all I n).Nodup := by
  refine List.nodup_append.mpr ⟨image_unique _ (fun _ _ e => Sum.inl.inj e) I.once,
    image_unique _ (fun _ _ e => Sum.inr.inj e)
      (pairs_once I.once (pairs_once I.once (indices n).1)),?_⟩
  intro a h b k e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
  contradiction

theorem all_mem (I : Instance V) (n : Nat) (z : Node V n) : z ∈ all I n := by
  cases z with
  | inl v => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,I.complete v,rfl⟩))
  | inr p =>
    obtain ⟨x,y,i⟩ := p
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,
      pairs_mem.mpr ⟨I.complete x,pairs_mem.mpr ⟨I.complete y,(indices n).2 i⟩⟩,rfl⟩))

theorem all_length (I : Instance V) (n : Nat) :
    (all I n).length = I.vertices.length + I.vertices.length*(I.vertices.length*n) := by
  simp [all,pairs_size]

end Orienteering.Refine
