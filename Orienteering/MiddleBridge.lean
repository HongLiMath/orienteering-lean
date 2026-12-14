import Orienteering.MiddlePrice

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}

open DP
variable {η ε : Rat} {us : V → List (Atom V)} {M Z : Region V}


theorem priced_bridge (k : Middle I A l h η ε fs s gs q us)
    (fixed : A x = true) (y : V) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (keep : Retains f (joint fs s gs q))
    (trace : Blocks (fitted k.left k.right keep) f.graph full (members xs))
    (conn : Connected w.graph (members xs) full) (start : Z x) (finish : Z y)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w ε) (size : w.links.length ≤ n)
    (ord : Order (Charged (fitted k.left k.right keep) f.graph w.graph (members xs))
      (members xs) Z vs)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : menu I w a x y i j xs vs ⊆ slot.menu) :
    Bridge slot (4 * l) (Middle.budget I us fs x y zs η ε n)
      (rewardSet I Z) (rewardSet I (members xs)) := by
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨whole,sub,_⟩ := ord.stage (f := w) conn mem
  obtain ⟨⟨S,pt⟩,ys,rfl,m,credit,_,price⟩ :=
    menu_covers (f := w) I a i j ord conn start finish mem
  refine ⟨_,items m,by rw [credit]; exact Rat.le_refl,?_⟩
  have ub := k.cost_bound (f := f) (w := w) fixed y zs incl keep trace whole
    (sub start) unique tight size pt
  dsimp only
  rw [target,base]
  grind

theorem fitted_step (k : Middle I A l h η ε fs s gs q us)
    (start : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (tree : Tree f) (keep : Retains f (joint fs s gs q))
    (mv : Move f w b u z) (old : CloseEdges I fs f ε) (more : CloseEdges I fs w ε)
    (size : f.links.length ≤ n)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : stepMenu I f w (layerList I (through f fs s)) (commonRules I gs q fs s)
      a x y i j u z ⊆ slot.menu) :
    Bridge slot (4*l) (Middle.budget I us fs x y zs η ε (n+1))
      (score I f (commonRules I gs q fs s)) (score I w (commonRules I gs q fs s)) := by
  let ps := commonRules I gs q fs s
  let bs := layerList I (through f fs s)
  by_cases rise : score I f ps < score I w ps
  · rw [stepMenu,if_pos rise] at items
    have rules := fitted_spec k.left k.right keep
    have safe := fitted_safe k.left k.right keep start
    have blocks := fitted_connected k.left k.right keep
    obtain ⟨trace,large,edges,c,ord⟩ := rising_order I rules safe tree mv.tree blocks mv.only rise
    have missing := missing_on_rise I rules.2 safe tree mv rise
    obtain ⟨unique,bound⟩ := plan_links I f bs ps I.vertices tree.distinct missing
    let g := exchangePlan I f bs ps I.vertices u z
    have tight : CloseEdges I fs g.1 ε := by
      intro a b e
      rcases edges e with uv | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact old uv
      · exact more mv.inserted
      exact more (w.graph.symm mv.inserted)
    have cut := (pruneTree_spec I f rules.2).1
    have br := priced_bridge (f := f) (w := g.1) (a := a) (i := i) (j := j) k start y zs incl
      keep trace c (cut.root safe trivial) (cut.root (fitted_safe k.left k.right keep finish) trivial)
      unique tight (Nat.le_trans bound (Nat.succ_le_succ size)) ord slot target base items
    rw [score_eq,score_eq]
    exact br.append (.decrease (rewardSet_mono I large) (.stop _))
  exact .decrease (by unfold ps at rise; grind) (.stop _)

end Wood

end Orienteering.Growth.Param
