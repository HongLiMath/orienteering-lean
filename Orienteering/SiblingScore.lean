import Orienteering.Sibling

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


namespace Side

theorem score_eq (h : History I A l fs s) (fixed : A x = true) (mx : x ∈ xs)
    (d : Block fs s (members xs)) (same : members xs = members ys) :
    ordinaryScore I fs s xs = ordinaryScore I fs s ys := by
  let f := historyTree fs s
  obtain ⟨a,b⟩ := Wood.survivors_ok f xs (blockList_ok h).2
  obtain ⟨c,e⟩ := Wood.survivors_ok f ys (blockList_ok h).2
  rw [← same] at c
  have eq := a.unique c (Wood.induced_conn (h.subtree d)) mx (h.safe fixed) b e
  rw [ordinaryScore,ordinaryScore,Wood.localScore_eq,Wood.localScore_eq,eq]

theorem score_le (h : History I A l fs s) (fixed : A x = true) (mx : x ∈ xs)
    (d : Block fs s (members xs)) (sub : Prune.Sub (members xs) (members ys)) :
    ordinaryScore I fs s xs ≤ ordinaryScore I fs s ys := by
  let f := historyTree fs s
  obtain ⟨a,b⟩ := Wood.survivors_ok f xs (blockList_ok h).2
  have c := (Wood.survivors_ok f ys (blockList_ok h).2).1
  have le := c.preserve (fun _ t => sub (a.sub t)) (a.root (h.safe fixed) mx) (h.safe fixed)
    (a.connected (Wood.induced_conn (h.subtree d))) b (fun _ _ _ _ e => e)
  rw [ordinaryScore,ordinaryScore,Wood.localScore_eq,Wood.localScore_eq]
  exact rewardSet_mono I le

theorem sibling_le (u : Side I A l μ fee ε n fs s us H X B [p])
    (fixed : A x = true) (mx : x ∈ xs)
    (t : Sibling (Block fs s) (members ys) (members xs) (accepts p)) :
    withExtras I fs s ys [p] ≤ ordinaryScore I fs s xs := by
  let f := historyTree fs s
  obtain ⟨v,kv⟩ := block_point t.extra
  have leaf := t.leaf u.hist.forest (fun _ d => u.hist.subtree d) mx kv
  have cut : Blocks u.hierarchy f.graph (members ys) (members xs) := by
    have : Blocks u.hierarchy f.graph (members ys) (rest (members ys) (accepts p)) :=
      .cut (Or.inr ⟨p,.head _,rfl⟩) leaf (.stop _)
    rw [t.remove] at this
    exact this
  obtain ⟨a,b⟩ := Wood.survivors_ok f ys u.lists.2
  have c := a.connected (Wood.induced_conn (u.hist.subtree t.parent))
  have safe := u.avoid fixed
  have held := a.root safe (t.left mx)
  have inside := cut.preserve a.sub held safe c b (fun _ _ _ _ e => e)
  have old := (Wood.survivors_ok f xs (blockList_ok u.hist).2).1
  have transferred := more_rules (R := u.hierarchy) old (fun _ d => Or.inl d)
  have le := transferred.preserve inside held safe c b (fun _ _ _ _ e => e)
  rw [withExtras,ordinaryScore,Wood.localScore_eq,Wood.localScore_eq]
  exact rewardSet_mono I le

theorem add_branch (u : Side I A l μ fee ε n fs s us H X B [])
    (fixed : A x = true) (finish : A y = true) (zs : List V) (eqX : X = vertices x y zs)
    (incl : ∀ z, A z = true → X z) (holds : Prune.Sub X (members xs))
    (within : Prune.Sub (members ys) B)
    (t : Sibling (Block fs s) (members ys) (members xs) (accepts p))
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : removeAll I fs s ys a x y i j [p] ⊆ slot.menu) :
    Bridge slot (4*μ) (price I us fs x y zs fee ε n)
      (ordinaryScore I fs s xs) (ordinaryScore I fs s ys) := by
  have e := u.sibling incl fixed holds t
  have root := holds (incl _ fixed)
  exact .decrease (sibling_le e fixed root t)
    (e.release_bridge (a := a) (i := i) (j := j) fixed finish t.parent
      (t.left root) (t.left (holds (incl _ finish))) zs eqX (fun _ v => t.left (holds v))
      within slot target base items)

end Side

end

end Orienteering.Growth.Param
