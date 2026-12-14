import Orienteering.Expansion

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


theorem local_common_rules (h : History I A l fs s) (g : History I A r gs q)
    (fixed : A x = true) (d : Block fs s (members xs)) (root : x ∈ xs)
    (rules : Wood.Describes (commonHierarchy h gs q) ps) :
    let f := historyTree fs s
    Wood.localScore I f ps xs ≤ Side.ordinaryScore I fs s xs ∧
    Wood.localScore I f ps xs = Side.withExtras I fs s xs ps := by
  let f := historyTree fs s
  let T := commonHierarchy h gs q
  let R := withOld T (Rule fs) (fun _ p => h.hierarchy.member p)
  have union : Wood.Describes R (candidates fs ++ ps) := by
    intro D
    change T.rule D ∨ Rule fs D ↔ _
    rw [rules,rules_iff]
    simp only [List.mem_append]
    grind
  obtain ⟨a,b⟩ := Wood.survivors_ok f xs rules
  obtain ⟨c,e⟩ := Wood.survivors_ok f xs union
  have whole : Connected f.graph (members xs) full := Wood.induced_conn (h.subtree d)
  have safe : Safe R x := fun _ p => p.elim (fun t => piece_safe h g fixed t) (fun t => h.safe fixed t)
  have old : Stable h.hierarchy f.graph (members (Wood.survivors f ps xs)) := by
    apply extra_stable I (h.forest.restrict (fun _ _ => trivial)) whole
      (fun _ e => inside_connected (T := h.hierarchy) d (T.member e) (h.subtree d)
        (h.subtree (T.member e))) a b
    intro B v rule bv
    obtain ⟨_,t,dv,sub⟩ := cover_piece I
      (H := joint fs s gs q) (fun v => ⟨singleton_block h v,singleton_block g v⟩) rule bv
    exact ⟨_,Or.inl t,dv,sub⟩
  have inc := (Wood.survivors_ok f xs (blockList_ok h).2).1.preserve a.sub
    (a.root (r := x) (fun _ t => piece_safe h g fixed t) root)
    (h.safe fixed) (a.connected whole) old (fun _ _ _ _ edge => edge)
  have stable : Stable R f.graph (members (Wood.survivors f ps xs)) := by
    intro D rule
    rcases rule with p | p
    · exact b p
    exact old p
  have eq := (more_rules (R := R) a (fun _ m => .inl m)).unique c whole root safe stable e
  constructor
  · rw [Side.ordinaryScore,Wood.localScore_eq,Wood.localScore_eq]
    exact rewardSet_mono I inc
  rw [Side.withExtras,Wood.localScore_eq,Wood.localScore_eq,eq]

end

end Orienteering.Growth.Param
