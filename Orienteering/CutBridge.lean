import Orienteering.CutMenus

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

/-- Bound both endpoint accounts by the same tolerance. Only one
separating price minus slack can appear in the final walk. -/
def residual (I : Instance V) (fs : List (Frame V)) (us : V → List (Atom V))
    (x y : V) (zs : List V) :=
  2 * prices fs (across x y) - 2 * slack I.d (I.vertices.flatMap us) x y zs

def tolerance (n : Nat) (η ε : Rat) :=
  4 * ((n : Rat) * charge n η) + (6*((3*n+1 : Nat) : Rat) + 8)*ε

def bill (I : Instance V) (fs gs : List (Frame V)) (us ws : V → List (Atom V))
    (x y : V) (zs : List V) (η ε : Rat) :=
  let a := residual I fs us x y zs
  let b := residual I gs ws x y zs
  (if a ≤ b then b else a) + tolerance I.vertices.length η ε

theorem side_le (pos : 0 ≤ ε) (I : Instance V) (us : V → List (Atom V))
    (fs : List (Frame V)) (x y : V) (zs : List V) (fee : Rat) (n : Nat) :
    Side.price I us fs x y zs fee ε n ≤ trimCost I us fs x y zs fee ε (n+1) := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) pos
  unfold Side.price trimCost
  rw [Rat.natCast_add]
  grind

theorem bill_bounds (I : Instance V) (fs gs : List (Frame V)) (us ws : V → List (Atom V))
    (x y : V) (zs : List V) (η ε : Rat) :
    let d := bill I fs gs us ws x y zs η ε
    let n := I.vertices.length
    trimCost I us fs x y zs (charge n η) ε (3*n+1) ≤ d ∧
    trimCost I ws gs x y zs (charge n η) ε (3*n+1) ≤ d := by
  simp only [bill,residual,tolerance,trimCost]
  split <;> grind

include u in
theorem interpolate {vs : List V}
    (fixed : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (left : Truncation (Block fs s) (vertices x y zs) (members xs))
    (right : Truncation (Block gs q) (vertices x y zs) (members ys))
    (jointCut : Truncation (joint fs s gs q) (vertices x y zs) (members vs))
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (first : expansions I fs s a x y i j ⊆ slot.menu)
    (other : atBlock I fs s gs q a x y i j vs ⊆ slot.menu) :
    Bridge slot (4*l) (bill I fs gs us ws x y zs η ε)
      (ordinaryScore I fs s xs) (ordinaryScore I gs q ys) := by
  have b := jointCut.block
  have top := jointCut.sub
  have mx := top (incl x fixed)
  have my := top (incl y finish)
  have start := u.leftAdd.side u.leftSize jointCut u.middle.nonneg u.middle.loss incl
  have stop := u.extra.side u.rightSize jointCut u.middle.nonneg u.loss incl
  have openUp := start.expand (a := a) (i := i) (j := j) fixed finish zs rfl incl
    left b.1 top (fun _ v => v) slot target base first
  have cross := Wood.inside_path (a := a) (i := i) (j := j) u.middle fixed finish zs incl
    jointCut u.initial u.goal (fun _ d => u.middle.left.subtree d.1)
    (fun _ d => u.middle.right.subtree d.2) u.leftTight u.close u.leftSize slot target base
    (links gs) (fun _ t => Or.inl t) (fun _ t => Or.inr t)
    (fun _ t => other (List.mem_append.mpr (.inl t)))
  have endUp := stop.release_bridge (a := a) (i := i) (j := j) fixed finish b.2 mx my zs
    rfl top (fun _ v => v) slot target base (fun _ t => other (List.mem_append.mpr (.inr t)))
  have low := (local_common_rules u.middle.left u.middle.right fixed b.1 mx
    (common_other u.middle.left u.middle.right)).1
  have high := (local_common_rules u.middle.right u.middle.left fixed b.2 mx
    (commonRules_ok u.middle.right u.middle.left)).2
  rw [high] at cross
  have tail := score_le u.middle.right fixed (right.sub (incl x fixed)) right.block
    (right.least _ b.2 top)
  obtain ⟨le,ge⟩ := bill_bounds I fs gs us ws x y zs η ε
  have lf := Rat.le_trans (side_le u.middle.nonneg ..) le
  have rg := Rat.le_trans (side_le u.middle.nonneg ..) ge
  refine (raise_price openUp (fun _ t => t) rfl ?_).append (.decrease low
    ((raise_price cross (fun _ t => t) rfl ?_).append
    ((raise_price endUp (fun _ t => t) rfl ?_).append (.decrease tail (.stop _)))))
  all_goals grind

end Neighbors

end

end Orienteering.Growth.Param
