import Orienteering.LeafRotate

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {x y : V} {K : Region V}

def expose (f : Wood V) (ps : List (V → Bool)) (xs : List V) (y : V) :=
  (protecting ps y).any (eligible f.links xs)

theorem expose_iff (h : Lists T bs ps) :
    expose f ps xs y = true ↔ ∃ D, (protect T y).rule D ∧ Leaf f.graph (members xs) D := by
  simp only [expose,List.any_eq_true,eligible_iff]
  constructor
  · rintro ⟨p,m,k⟩
    exact ⟨_,((h.protectedBy y).2 _).mpr ⟨p,m,rfl⟩,k⟩
  rintro ⟨D,d,e⟩
  obtain ⟨p,m,rfl⟩ := ((h.protectedBy y).2 _).mp d
  exact ⟨p,m,e⟩

def orient (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V) (x y : V) :=
  if expose f ps xs y then rotate I f bs ps xs x y else rotate I f bs ps xs y x

theorem orient_ok (I : Instance V) (h : Lists T bs ps)
    (safe : Safe T v) (root : members xs v)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs))
    (ux : members xs x) (uy : members xs y)
    (stable : Stable T (plus f.graph x y) (members xs))
    (run : Blocks T f.graph (members xs) K) (last : Stable T f.graph K)
    (changed : members xs ≠ K) :
    let g := (orient I f bs ps xs x y).1
    let vs := (orient I f bs ps xs x y).2
    (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph x y).edge i j) ∧
      Forest g.graph (members xs) ∧ Connected g.graph (members xs) full ∧
      Order (Charged T f.graph g.graph (members xs)) (members xs) K vs := by
  unfold orient
  split
  · rename_i exposed
    exact rotate_ok I h safe root tree conn blocks ux uy stable
      ((expose_iff h).mp exposed) run last
  rename_i no
  have someRule : ∃ D, T.rule D ∧ Leaf f.graph (members xs) D := by
    generalize eq : members xs = W at run changed ⊢
    cases run with
    | stop => exact (changed rfl).elim
    | cut d e _ => exact ⟨_,d,e⟩
  obtain ⟨D,d,e⟩ := someRule
  have nx := (separating stable d e).resolve_right (fun ny =>
    no ((expose_iff h).mpr ⟨D,⟨d,ny⟩,e⟩))
  rw [plus_comm] at stable
  have result := rotate_ok I h safe root tree conn blocks uy ux stable ⟨D,⟨d,nx⟩,e⟩ run last
  rw [plus_comm] at result
  exact result

def augment (f : Wood V) (x y : V) : Wood V := ⟨f.name,(x,y) :: f.links⟩

omit [DecidableEq V] in
theorem augment_graph (f : Wood V) (x y : V) :
    (augment f x y).graph = plus f.graph x y := by
  suffices eq : (augment f x y).graph.edge = (plus f.graph x y).edge by
    cases a : (augment f x y).graph
    cases b : plus f.graph x y
    rw [a,b] at eq
    simp_all
  funext i j
  simp [augment,graph,plus]
  grind

end Wood

end Orienteering.Growth.Param
