import Orienteering.AdjacentCut

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)

variable {K L R : Region V} {b₀ : V → Bool}

open Side

namespace Neighbors
variable (u : Neighbors I A l r η ε fs s gs q us ws)

def atBlock (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) (a x y : V) (i j : Nat) (xs : List V) :=
  let ps := commonRules I gs q fs s
  let b := historyTree gs q
  Wood.insideTrees I (historyTree fs s) b fs s xs ps a x y i j b.links ++
    removeAll I gs q xs a x y i j ps

def masks (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) (x y : V) :=
  (commonList I fs s gs q).filter fun p => p x && p y

def table (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) (a x y : V) (i j : Nat) :=
  expansions I fs s a x y i j ++
    (masks I fs s gs q x y).flatMap fun p => atBlock I fs s gs q a x y i j (inBlock I p)

def tableSize (n : Nat) := maskBound n * (maskBound n * n) + maskBound n * (3*n*n + maskBound n*n)

include u

theorem sizes (fixed : A x = true) (finish : A y = true) (a : V) (i j : Nat)
    (d : joint fs s gs q (members xs)) (root : x ∈ xs) (endpt : y ∈ xs) :
    SoundMenu I y (3*I.vertices.length*I.vertices.length + maskBound I.vertices.length*I.vertices.length)
      (atBlock I fs s gs q a x y i j xs) := by
  have first := Wood.inside_size u.middle.left u.middle.right fixed finish u.initial u.goal
    (fun _ d => u.middle.left.subtree d.1) (fun _ d => u.middle.right.subtree d.2)
    d root endpt a i j _ (fun _ t => Or.inl t)
  have test : Truncation (joint fs s gs q) full full :=
    ⟨u.middle.whole,fun _ z => z,fun _ _ sub => sub⟩
  have last := u.extra.side u.rightSize test u.middle.nonneg u.loss (fun _ _ => trivial)
  have bound : (commonRules I gs q fs s).length ≤ maskBound I.vertices.length :=
    Nat.le_trans (commonRules_size ..)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ u.gsize))
  exact SoundMenu.append (SoundMenu.more first (Nat.mul_le_mul_right _ u.rightSize))
    (SoundMenu.more (last.release_size fixed finish d.2 root endpt a i j)
      (Nat.mul_le_mul_right _ bound))

theorem all_sizes (fixed : A x = true) (finish : A y = true) (a : V) (i j : Nat) :
    SoundMenu I y (tableSize I.vertices.length) (table I fs s gs q a x y i j) := by
  have le : (blockList I fs s).length ≤ maskBound I.vertices.length := by
    rw [blockList_size]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ u.fsize)
  refine (expansions_size u.middle.left fixed finish u.fsize a i j).append (SoundMenu.flat ?_
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) le)))
  intro p m
  obtain ⟨mem,ends⟩ := List.mem_filter.mp m
  obtain ⟨a',b'⟩ := (Bool.and_eq_true _ _).mp ends
  exact u.sizes fixed finish a i j
    ((commonList_ok u.middle.left u.middle.right _).mpr ⟨p,mem,inBlock_eq ..⟩)
    (by simp [inBlock,I.complete,a']) (by simp [inBlock,I.complete,b'])

end Neighbors

end

end Orienteering.Growth.Param
