import Orienteering.HybridReplace

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

def insert (I : Instance V) (f b : Wood V) (p q : V) : Wood V :=
  if (p,q) ∈ oriented f then f else
  match selectEdge I f b p q with
  | none => f
  | some (i,j) =>
    let color := paint I f i j
    if color p then replace f color p q else replace f color q p

theorem insert_move (a : Tree f) (k : Tree b) (I : Instance V) (e : b.graph.edge p q) :
    Move f (insert I f b p q) b p q := by
  unfold insert
  split
  · rename_i yes
    exact ⟨a,(oriented_iff ..).mp yes,fun _ _ h _ => h,fun _ _ h => .inl h,
      fun _ d _ => d,Nat.le_refl _⟩
  rename_i no
  have missing := mt (oriented_iff f p q).mpr no
  obtain ⟨i,j,eq,⟨_,_,ki,kj,ij⟩,ne⟩ := selected a k I e
  rw [eq]
  have del := a.cut I ij
  have target := k.cut I e
  dsimp only
  split
  · rename_i tag
    have jp := (paint_iff ..).mp tag
    exact replace_move a (paint_iff I f i j) del target (fun e => kj (e.mp ki)) jp
      (fun jq => ne (iff_of_true jp jq)) missing
  rename_i tag
  have jp := mt (paint_iff ..).mpr tag
  have jq := Classical.byContradiction fun nq => ne (iff_of_false jp nq)
  exact (replace_move a (paint_iff I f i j) del target.flip (fun e => (e.mpr kj) ki)
    jq jp (fun h => missing (f.graph.symm h))).reverse

end Wood

end Orienteering.Growth.Param
