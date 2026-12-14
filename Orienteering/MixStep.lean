import Orienteering.MixBridge

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

variable {τ W β : Rat} {zs ys rs : List V} {us : V → List (Atom V)}
  {L R : Discount.Gap.Slot V → Rat} {slot : DP.Slot V} {o : Plan V} {n : Nat}
  {g : Wood V} {anchors : List V} {Y : Region V}

variable (a₀ : Setup I A o l r η limit τ m js us anchors zs Y (members rs) β W L R)


def score (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat) (rs : List V) (f : Wood V) :=
  Wood.localScore I f (masks I A o.H l r) rs

def oneStep (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat) (rs : List V)
    (f w : Wood V) (i j : V) :=
  if score I A o l r rs f < score I A o l r rs w then
    let ps := masks I A o.H l r
    let g := Wood.exchangePlan I f (levels I A l f) ps rs i j
    (entries I o g.1 (Wood.augmentedSet f ps rs i j) g.2).take I.vertices.length
  else []

theorem step_size (I : Instance V) (A : V → Bool) (o : Plan V) (l r : Rat) (rs : List V)
    (f w : Wood V) (i j : V) :
    (oneStep I A o l r rs f w i j).length ≤ I.vertices.length := by
  unfold oneStep
  split
  · exact List.length_take_le ..
  simp

include a₀ in
theorem Setup.one (p : Window I A o.H l r η k f) (next : Window I A o.H l r η k w)
    (mk : k ≤ m) (mv : Wood.Move f w b i j) (size : f.links.length ≤ n)
    (target : slot.target = reward I o.x o.y zs)
    (base : slot.base = 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)))
    (items : oneStep I A o l r rs f w i j ⊆ slot.menu) :
    Bridge slot (4*l) (budget I A o l η τ us anchors zs W L R (n+1))
      (score I A o l r rs f) (score I A o l r rs w) := by
  let ps := masks I A o.H l r
  let bs := levels I A l f
  by_cases rise : score I A o l r rs f < score I A o l r rs w
  · rw [oneStep,if_pos rise] at items
    have a := a₀.grid
    have rules := a.rules p
    have safe := a.safe p a.fixed
    have blocks := a.compatible p a₀.cut.block (Closed.inside a₀.covered)
    obtain ⟨trace,large,edges,conn,ord⟩ := Wood.local_order I rules safe a₀.root p.tree mv
      (a₀.connected p) (a₀.connected next) blocks rise
    have missing := Wood.local_missing I rules.2 safe a₀.root (a₀.connected p) p.tree mv rise
    obtain ⟨unique,bound⟩ := Wood.plan_links I f bs ps rs p.tree.distinct missing
    have valid := preserve (seeded a.here a.pair a.fixed a.mesh a.reach p)
      (seeded a.here a.pair a.fixed a.mesh a.reach next) mv.inserted edges
    have small := (Wood.survivors_ok f rs rules.2).1
    let plan := Wood.exchangePlan I f bs ps rs i j
    let ys := Wood.augmentedSet f ps rs i j
    have sub : entries I o plan.1 ys plan.2 ⊆ slot.menu := by
      have count := (entries_size I o plan.1 ys plan.2).1
      have short := Nat.le_trans (Nat.le_of_eq count) (ord.length I)
      rw [← List.take_of_length_le short]
      exact items
    have br := a₀.bridge p mk trace ord conn (fun _ h => small.root (a.safe p h) (a₀.pins h))
      (fun _ h => small.root (a.used p h) (a₀.covered h))
      ⟨i,j,edges⟩ unique valid.1 (Nat.le_trans bound (Nat.succ_le_succ size)) valid.2 target base sub
    unfold score
    rw [Wood.localScore_eq,Wood.localScore_eq]
    exact br.append (.decrease (rewardSet_mono I large) (.stop _))
  exact .decrease (by grind) (.stop _)


end Mix

end Orienteering.Growth.Completion
