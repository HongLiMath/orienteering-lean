import Orienteering.MixLocal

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

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}

variable {τ : Rat} {zs ys : List V} {us ws : V → List (Atom V)}


abbrev shared (I : Instance V) (A : V → Bool) (l r : Rat) :=
  joint (run I A l).periods (run I A l).last (run I A r).periods (run I A r).last

def Window (I : Instance V) (A : V → Bool) (H : Pairs V) (l r η : Rat)
    (k : Nat) (f : Wood V) :=
  Wood.Between (spliceTree I A H l r (((k+1 : Nat) : Rat)*η))
    (spliceTree I A H l r ((k : Rat)*η)) f

structure Grid (I : Instance V) (A : V → Bool) (x : V) (l r η limit : Rat)
    (m : Nat) (js : List Job) : Prop where
  here : job I A ∈ js
  pair : Consecutive (grid js limit η m) l r
  fixed : A x = true
  mesh : 0 ≤ η
  cover : limit ≤ (m : Rat)*η
  diam : ∀ z, I.d x z ≤ limit

variable (c₀ : Grid I A x l r η limit m js)

include c₀ in
theorem Grid.sides : 0 ≤ l ∧ l ≤ r ∧ 0 ≤ r := by
  have p := local_gap c₀.here c₀.pair
  exact ⟨p.low,p.order,Rat.le_trans p.low p.order⟩

include c₀ in
theorem Grid.reach (z : V) : I.d x z ≤ (m : Rat)*η := Rat.le_trans (c₀.diam z) c₀.cover

include c₀ in
theorem Grid.loss :
    let J := shared I A l r
    prices (run I A l).periods (weightOf (lost J)) ≤ 2*error I.vertices.length η ∧
    prices (run I A r).periods (weightOf (lost J)) ≤ 2*error I.vertices.length η := by
  obtain ⟨us,u⟩ := (record I A c₀.sides.1).1.ledger
  obtain ⟨ws,w⟩ := (record I A c₀.sides.2.2).1.ledger
  have near := fun g (a : Weights g) =>
    endpoint_prices c₀.here c₀.pair c₀.fixed c₀.mesh c₀.reach a
  dsimp only
  rw [← measured_sum u,← measured_sum w]
  exact ⟨lost_bound u w (fun _ => Iff.rfl) near,
    lost_bound w u (fun _ => and_comm) (fun g a => ⟨(near g a).2,(near g a).1⟩)⟩

omit [DecidableEq V] in
theorem Merged.later (le : Later q s) (merged : Merged q H) :
    Merged s H := fun e m => le (merged e m)

omit [DecidableEq V] in
theorem enlarge_more (le : Later q s) (A : V → Bool) (X : Region V) :
    Prune.Sub (enlarge A q X) (enlarge A s X) := by
  rintro i (a | ⟨j,m,eq⟩)
  · exact .inl a
  exact .inr ⟨j,m,le eq⟩

include c₀ in
theorem Grid.samples (pos : 0 ≤ τ) :
    Later (sample I A l τ) (sample I A r τ) :=
  fun i j e => pair_test I c₀.fixed c₀.sides.1 c₀.sides.2.1 pos i j e

include c₀ in
theorem Grid.aligned (w : Window I A H l r η k f) :
    (∀ d ∈ (run I A l).periods, Later d.before (sample I A l ((k : Rat)*η)) →
      Aligned I H d.before f) ∧
    (∀ d ∈ (run I A r).periods, Later (sample I A r (((k+1 : Nat) : Rat)*η)) d.before →
      Aligned I H d.before f) :=
  around c₀.fixed c₀.sides.1 c₀.sides.2.1 (Rat.mul_nonneg Rat.natCast_nonneg c₀.mesh)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_succ k)) c₀.mesh) w


end

end Mix

end Orienteering.Growth.Completion
