import Orienteering.MixRules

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


/-- All hypotheses concerning the comparison walk are confined to
the proof. In particular, the enumeration will loop over masks for
the truncation block. -/
structure Setup (I : Instance V) (A : V → Bool) (o : Plan V)
    (l r η limit τ : Rat) (m : Nat) (js : List Job) (us : V → List (Atom V))
    (anchors zs : List V) (Y B : Region V) (β W : Rat) (L R : Discount.Gap.Slot V → Rat) :
    Prop where
  grid : Grid I A o.x l r η limit m js
  ledger : Ledger I A l (run I A l).periods (run I A l).last us
  paths : Anchored I A o.H anchors
  suit : Priced I A o β W L R
  incl : ∀ z, A z = true → z ∈ route o.x o.y zs
  pos : 0 ≤ τ
  merged : Merged (sample I A l τ) o.H
  sub : Prune.Sub Y (enlarge A (sample I A l τ) (vertices o.x o.y zs))
  contains : Prune.Sub (vertices o.x o.y zs) Y
  covered : Prune.Sub (onPath o.H) B
  cut : Truncation (shared I A l r) Y B

variable (a₀ : Setup I A o l r η limit τ m js us anchors zs Y B β W L R)

include a₀ in
theorem Setup.pins (m : A v = true) : B v :=
  a₀.cut.sub (a₀.contains (a₀.incl v m))

include a₀ in
theorem Setup.root : B o.x := a₀.pins a₀.grid.fixed

include a₀ in
theorem Setup.connected (p : Window I A o.H l r η k f) :
    Connected f.graph full B := a₀.grid.keep p _ a₀.cut.block (Closed.inside a₀.covered)

theorem Step.supports (h : Step I A H f g xs) :
    Discount.Gap.Spans g.graph xs (H ++ paid I H g xs) := by
  refine ⟨h.whole,?_⟩
  intro i mi j mj e
  by_cases eq : (seed I H).name i = (seed I H).name j
  · rcases initial_edge (h.inside e eq) with m | m
    · exact .inl (List.mem_append.mpr (.inl m))
    exact .inr (List.mem_append.mpr (.inl m))
  rcases e with a | a
  · exact .inl (List.mem_append.mpr (.inr (paid_iff.mpr ⟨a,mi,mj,eq⟩)))
  exact .inr (List.mem_append.mpr (.inr (paid_iff.mpr ⟨a,mj,mi,Ne.symm eq⟩)))

noncomputable def budget (I : Instance V) (A : V → Bool) (o : Plan V) (l η τ : Rat)
    (us : V → List (Atom V)) (anchors zs : List V) (W : Rat)
    (L R : Discount.Gap.Slot V → Rat) (n : Nat) :=
  let fs := (run I A l).periods
  2*prices fs (across o.x o.y) - 2*slack I.d (I.vertices.flatMap us) o.x o.y zs +
    o.change I W L R - 4*prices fs (unit o.H anchors) + rounding I.vertices.length n η τ

theorem Setup.entry (p : Window I A o.H l r η k f) (mk : k ≤ m)
    (trace : Blocks (a₀.grid.hierarchy p) f.graph B M)
    (step : Step I A o.H f g xs)
    (pt : Point (a₀.grid.hierarchy p) f.graph g.graph M (members xs) S v)
    (size : g.links.length ≤ n)
    (tight : ∀ ⦃i j⦄, g.graph.edge i j → (seed I o.H).name i ≠ (seed I o.H).name j →
      I.d i j ≤ prices (run I A l).periods (across i j) + 2*error I.vertices.length η) :
    let e := o.offer I xs (paid I o.H g xs)
    e.credit = rewardSet I (members xs) ∧
    e.cost ≤ 2*(length I o.x o.y zs - (I.d o.a o.y - I.d o.a o.x)) +
      4*l*(rewardSet I (Prune.rest (members xs) (one v)) - reward I o.x o.y zs) +
      budget I A o l η τ us anchors zs W L R n := by
  have h : Local I A o.H anchors (shared I A l r) f g (a₀.grid.hierarchy p) M
      (vertices o.x o.y zs) Y B xs S v o.x :=
    ⟨step,a₀.paths,a₀.grid.fixed,a₀.incl,a₀.cut,a₀.covered,a₀.grid.layer p,a₀.grid.keep p,
     a₀.grid.safe p a₀.grid.fixed,trace,pt⟩
  have pay := a₀.grid.comparison a₀.ledger h p mk (fun _ => Iff.rfl)
    a₀.pos a₀.merged a₀.sub a₀.contains (Nat.le_trans (List.length_filter_le _ _) size) tight
  obtain ⟨credit,price⟩ := a₀.suit.price step.pins step.supports
  dsimp only [budget] at pay ⊢
  exact ⟨credit,by grind⟩


end Mix

end Orienteering.Growth.Completion
