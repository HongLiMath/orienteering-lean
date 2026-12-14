import Orienteering.SidePrice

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

namespace Side
variable (u : Side I A l μ fee ε n fs s us H X B ps)

def withExtras (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V)
    (ps : List (V → Bool)) :=
  Wood.localScore I (historyTree fs s) (candidates fs ++ ps) xs

def bigger (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.survivors (historyTree fs s) (Wood.exceptFor I (candidates fs ++ ps) p) xs

def order (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.restore I (historyTree fs s) (blockList I fs s) (candidates fs ++ ps) xs p

def removeOne (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V)
    (ps : List (V → Bool)) (p : V → Bool) (a x y : V) (i j : Nat) :=
  Wood.menu I (historyTree fs s) a x y i j (bigger I fs s xs ps p) (order I fs s xs ps p)

def removeAll (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V) (a x y : V)
    (i j : Nat) : List (V → Bool) → List (Arc V)
  | [] => []
  | p :: ps => removeOne I fs s xs (p :: ps) p a x y i j ++ removeAll I fs s xs a x y i j ps

def ordinaryScore (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V) :=
  Wood.localScore I (historyTree fs s) (candidates fs) xs

include u in
theorem removal (fixed : A x = true) (p : V → Bool) (d : Block fs s (members xs))
    (root : x ∈ xs) :
    let f := historyTree fs s
    let M := members (bigger I fs s xs ps p)
    let K := members (Wood.survivors f (candidates fs ++ ps) xs)
    Blocks u.hierarchy f.graph (members xs) M ∧
      Wood.Order (Charged u.hierarchy f.graph f.graph M) M K (order I fs s xs ps p) := by
  let f := historyTree fs s
  have des := (u.lists.exceptFor I p).2
  have b := (Wood.survivors_ok f xs des).1
  refine ⟨b.extend (.stop _),Wood.rule_order (f := f) I u.lists p (u.avoid fixed)
    root (u.hist.forest.restrict (fun _ _ => trivial)) (Wood.induced_conn (u.hist.subtree d)) ?_⟩
  exact Wood.restricted (T := u.hierarchy) d (fun _ t => u.hist.subtree t)

theorem tail_le (a : Side I A l μ fee ε n fs s us H X B (p :: ps)) (fixed : A x = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) :
    withExtras I fs s xs ps ≤ value I (bigger I fs s xs (p :: ps) p) := by
  let f := historyTree fs s
  have v := a.restrict (qs := ps) (fun _ m => .tail _ m)
  obtain ⟨target,stable⟩ := Wood.survivors_ok f xs v.lists.2
  have big := (Wood.survivors_ok f xs (a.lists.exceptFor I p).2).1
  have fewer : ∀ ⦃D⦄, (select a.hierarchy (fun D => D ≠ accepts p)).rule D →
      v.hierarchy.rule D := by
    rintro D ⟨old | ⟨q,m,eq⟩,diff⟩
    · exact Or.inl old
    rcases List.mem_cons.mp m with same | t
    · subst q; contradiction
    exact Or.inr ⟨q,t,eq⟩
  have inc := (more_rules big fewer).preserve target.sub (target.root (v.avoid fixed) root)
    (v.avoid fixed) (target.connected (Wood.induced_conn (v.hist.subtree d))) stable
    (fun _ _ _ _ e => e)
  rw [withExtras,Wood.localScore_eq,Strip.same_value]
  exact rewardSet_mono I inc

end Side

end

end Orienteering.Growth.Param
