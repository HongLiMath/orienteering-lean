import Orienteering.MixCover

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


/-- Induced edges paid by doubling the forest. Virtual connections
are handled by the prescribed trips in the gap algorithm. -/
def paid (I : Instance V) (H : Pairs V) (g : Wood V) (xs : List V) :=
  g.links.filter fun e =>
    decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ (seed I H).name e.1 ≠ (seed I H).name e.2)

variable {g : Wood V} {n : Nat} {ε : Rat}

theorem paid_iff :
    (i,j) ∈ paid I H g xs ↔ (i,j) ∈ g.links ∧ i ∈ xs ∧ j ∈ xs ∧
      (seed I H).name i ≠ (seed I H).name j := by
  simp [paid]

theorem kept (I : Instance V) (H : Pairs V) (g : Wood V) (xs : List V) :
    ∀ e ∈ paid I H g xs, members xs e.1 ∧ members xs e.2 := by
  rintro ⟨i,j⟩ e
  obtain ⟨_,a,b,_⟩ := paid_iff.mp e
  exact ⟨a,b⟩

theorem subset (I : Instance V) (H : Pairs V) (g : Wood V) (xs : List V) :
    (paid I H g xs).Sublist (g.induced xs) := by
  let p := fun e : V × V => decide ((seed I H).name e.1 ≠ (seed I H).name e.2)
  have eq : paid I H g xs = (g.induced xs).filter p := by
    simp [paid,Wood.induced,List.filter_filter,p,Bool.and_comm,Bool.and_assoc]
  rw [eq]
  exact List.filter_sublist

/-- Conditions on a single state in an exchange. The reference tree
f remains fixed while vertices of g are peeled. -/
structure Step (I : Instance V) (A : V → Bool) (H : Pairs V) (f g : Wood V)
    (xs : List V) : Prop where
  tree : f.Tree
  extra : ∃ u z, ∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph u z).edge i j
  distinct : NoRepeat g.links
  whole : Connected g.graph (members xs) full
  pins : ∀ ⦃u⦄, A u = true → u ∈ xs
  used : ∀ ⦃u⦄, onPath H u → u ∈ xs
  inside : ∀ ⦃i j⦄, g.graph.edge i j → (seed I H).name i = (seed I H).name j →
    (seed I H).graph.edge i j

theorem preserve (old : Seeded I H fs ε f) (new : Seeded I H fs ε w)
    (edge : w.graph.edge i j) (all : ∀ ⦃u z⦄, g.graph.edge u z → (plus f.graph i j).edge u z) :
    (∀ ⦃u z⦄, g.graph.edge u z → (seed I H).name u = (seed I H).name z →
      (seed I H).graph.edge u z) ∧
    (∀ ⦃u z⦄, g.graph.edge u z → (seed I H).name u ≠ (seed I H).name z →
      I.d u z ≤ prices fs (across u z) + ε) := by
  have either : ∀ ⦃u z⦄, g.graph.edge u z → f.graph.edge u z ∨ w.graph.edge u z := by
    intro u z e
    rcases all e with uv | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl uv
    · exact .inr edge
    exact .inr (w.graph.symm edge)
  exact ⟨fun _ _ e => (either e).elim (fun a => old.internal a) (fun a => new.internal a),
    fun _ _ e => (either e).elim (fun a => old.tight a) (fun a => new.tight a)⟩


end Mix

end Orienteering.Growth.Completion
