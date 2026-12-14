import Orienteering.CommonBridge

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us : V → List (Atom V)}

/-- Fix one order of the common masks for both trees. -/
def jointRules (I : Instance V) (A : V → Bool) (l r : Rat) :=
  let f := run I A l
  let g := run I A r
  commonRules I g.periods g.last f.periods f.last

def jointScore (I : Instance V) (A : V → Bool) (l r t : Rat) :=
  Wood.score I (completeTree I A t) (jointRules I A l r)

def finalMenu (I : Instance V) (A : V → Bool) (l r : Rat) (a x y : V) (i j : Nat) :=
  let g := run I A r
  release I g.periods g.last a x y i j (jointRules I A l r)

omit [DecidableEq V] in
theorem joint_comm (fs : List (Frame V)) (s : State V) (gs : List (Frame V)) (q : State V) :
    joint fs s gs q = joint gs q fs s := funext fun _ => propext and_comm

theorem common_other (h : History I A l fs s) (g : History I A r gs q) :
    Wood.Describes (commonHierarchy h gs q) (commonRules I gs q fs s) := by
  intro D
  rw [← commonRules_ok g h]
  change pieces fs gs (joint fs s gs q) D ↔ _
  rw [joint_comm fs s gs q,pieces,pieces,or_comm]

theorem joint_left (I : Instance V) (fixed : A x = true) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    jointScore I A l r l ≤ value I (treeSet I A l) := by
  have h := (record I A lo).1
  have g := (record I A hi).1
  let f := completeTree I A l
  let ps := jointRules I A l r
  let T := commonHierarchy h (run I A r).periods (run I A r).last
  have rules : Wood.Describes T ps := common_other h g
  obtain ⟨cut,stable⟩ := Wood.pruneTree_spec I f rules
  have whole := (spanning I lo fixed).2.1
  have live : Stable h.hierarchy f.graph (Wood.pruneTree I ps f) := by
    apply extra_stable I h.forest whole (fun _ e => h.subtree (T.member e)) cut stable
    intro B v b bv
    obtain ⟨p,m,dv,sub⟩ := covered_rules g h (.inr b) bv
    exact ⟨_,(rules _).mpr ⟨p,m,rfl⟩,dv,sub⟩
  have sub := h.pruned.1.preserve cut.sub
    (cut.root (r := x) (fun _ d => piece_safe h g fixed d) trivial)
    (h.safe fixed) (cut.connected whole) live (fun _ _ _ _ e => e)
  rw [jointScore,Wood.score_eq,Strip.same_value]
  exact rewardSet_mono I sub

theorem joint_right (I : Instance V) (fixed : A x = true) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    jointScore I A l r r =
      extendedScore I (run I A r).periods (run I A r).last (jointRules I A l r) := by
  have eq := common_pruning (record I A hi).1 (record I A lo).1 fixed (spanning I hi fixed).2.1
  rw [jointScore,extendedScore,Wood.score_eq,Wood.score_eq]
  exact congrArg (rewardSet I) eq

theorem at_grid (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (diam : ∀ z, I.d x z ≤ limit)
    (k : Ledger I A r (run I A r).periods (run I A r).last us) :
    Addition I A l r η (run I A r).periods (run I A r).last us (jointRules I A l r) := by
  have gap := local_gap here pair
  have pos := Rat.le_trans gap.low gap.order
  have h := (record I A pos).1
  exact ⟨h,k,(spanning I pos fixed).2.1,mesh,gap.order,
    cap_earlier h k (capped here pair mesh cover) (h.deadline fixed diam),
    extras_at_grid here pair fixed mesh cover diam k⟩

end Orienteering.Growth.Param
