import Orienteering.MixGrid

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

variable {c₀ : Grid I A x l r η limit m js}


def allowance (N n : Nat) (η τ : Rat) :=
  4*((n : Rat)+2)*(2*error N η) + 8*τ + 2*((n : Rat)+6)*Timed.tolerance N η

theorem Grid.integral (grid : Grid I A x l r η limit m js)
    (h : Local I A H anchors (shared I A l r) f g T M X Y B xs S v x)
    (w : Window I A H l r η k f) (mk : k ≤ m)
    (rules : ∀ D, pieces (run I A l).periods (run I A r).periods (shared I A l r) D →
      ¬ hits (onPath H) D → T.rule D)
    (pos : 0 ≤ τ) (merged : Merged (sample I A l τ) H)
    (sub : Prune.Sub Y (enlarge A (sample I A l τ) X)) (size : (paid I H g xs).length ≤ n) :
    let fs := (run I A l).periods
    prices fs (fun D => count D (paid I H g xs)) +
      2*prices fs (onChain S v) + 2*prices fs (unit H anchors) + 2*prices fs (surrounds X) ≤
      2*prices fs (met (members xs)) + allowance I.vertices.length n η τ := by
  let J := shared I A l r
  obtain ⟨lo,_,hi⟩ := grid.sides
  have a := (record I A lo).1
  have b := (record I A hi).1
  have lower := fee_total a (clock I A lo pos) J n
  have upper := fee_total b (clock I A hi pos) J n
  have along := grid.aligned w
  have sign := signed (F := members xs) h.paths (h.step.pins h.fixed)
    (h.safe h.point.rule) X v size
  have subR := sub.trans (enlarge_more (grid.samples pos) A X)
  have swap : J = joint (run I A r).periods (run I A r).last (run I A l).periods (run I A l).last :=
    joint_comm ..
  have ub := Timed.switch_bound grid.here grid.pair grid.fixed grid.mesh grid.reach mk sign
    (fee (sample I A l τ) J n) (fee (sample I A r τ) J n)
    (fun d e => ⟨(fee_parts _ _ _ (a.snapshot e).delay).2.2, fun le =>
      h.frame a b rfl (fun D p => rules D (.inl p)) merged sub size e (along.1 d e le)⟩)
    (fun d e => ⟨(fee_parts _ _ _ (b.snapshot e).delay).2.2, fun le =>
      h.frame b a swap (fun D p => rules D (.inr p)) (Merged.later (grid.samples pos) merged)
        subR size e (along.2 d e le)⟩)
  rw [bill_total] at ub
  have nn : 0 ≤ 2*((n : Rat)+2) := by have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind
  have low := Rat.mul_le_mul_of_nonneg_left grid.loss.1 nn
  have high := Rat.mul_le_mul_of_nonneg_left grid.loss.2 nn
  dsimp only [J] at lower upper ub
  dsimp only [allowance]
  grind


end

end Mix

end Orienteering.Growth.Completion
