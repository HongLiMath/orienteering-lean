import Orienteering.MixPay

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


theorem edge_cost (close : ∀ ⦃i j⦄, g.graph.edge i j →
    (seed I H).name i ≠ (seed I H).name j → I.d i j ≤ prices fs (across i j) + ε)
    (size : (paid I H g xs).length ≤ n) (pos : 0 ≤ ε) :
    cost I (paid I H g xs) ≤ prices fs (fun D => count D (paid I H g xs)) + (n : Rat)*ε := by
  let es := paid I H g xs
  have near : ∀ e ∈ es, I.d e.1 e.2 ≤ prices fs (across e.1 e.2) + ε := by
    rintro ⟨i,j⟩ e
    obtain ⟨a,_,_,b⟩ := paid_iff.mp e
    exact close (.inl a) b
  have le := compare_sum _ _ _ near
  rw [add_sum,flat_fee] at le
  change cost I es ≤ prices fs (fun D => count D es) + _
  unfold prices
  simp only [incidence_swap]
  rw [swap fs es (fun d e => period d.before d.move.1 (across e.1 e.2))]
  exact Rat.le_trans le (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) pos))

theorem debt (a : Middle I A l r η ε fs s gs q us)
    (h : Local I A H anchors (joint fs s gs q) f g T M X Y B xs S v x)
    (sub : Prune.Sub X Y)
    (rules : ∀ D, T.rule D ↔ pieces fs gs (joint fs s gs q) D ∧ ¬ hits (onPath H) D) :
    priceOn I us (members xs) - priceOn I us X ≤
      l * (rewardSet I (Prune.rest (members xs) (one v)) - rewardSet I X) +
      chainPrice I us S v + (I.vertices.length : Rat)*Param.charge I.vertices.length η + ε := by
  let R := guarded (commonHierarchy a.left gs q) H
  have alloc := a.alloc R X h.incl (fun _ b => b.1) (fun _ d => d.1)
  have safe : Safe R x := fun _ r => piece_safe a.left a.right h.fixed r.1
  have pay := payment h.point alloc h.cut.block.1 (sub.trans h.cut.sub) (h.incl _ h.fixed) safe
    h.trace rules (fun _ d => ((rules _).mp d).2) h.blocks
  have take := share_cost a.whole a.loss (members xs)
  have base := shared_price (joint fs s gs q) us I X
  have chain := shared_chain (joint fs s gs q) us I S v
  grind

def rounding (N n : Nat) (η τ : Rat) :=
  4*((N : Rat)*Param.charge N η) + 2*allowance N n η τ +
    (2*(n : Rat)+4)*(2*error N η)

theorem Grid.comparison (grid : Grid I A x l r η limit m js)
    (ledger : Ledger I A l (run I A l).periods (run I A l).last us)
    (h : Local I A H anchors (shared I A l r) f g T M (vertices x y zs) Y B xs S v x)
    (w : Window I A H l r η k f) (mk : k ≤ m)
    (rules : ∀ D, T.rule D ↔ pieces (run I A l).periods (run I A r).periods (shared I A l r) D ∧
      ¬ hits (onPath H) D)
    (pos : 0 ≤ τ) (merged : Merged (sample I A l τ) H)
    (sub : Prune.Sub Y (enlarge A (sample I A l τ) (vertices x y zs)))
    (incl : Prune.Sub (vertices x y zs) Y)
    (size : (paid I H g xs).length ≤ n)
    (tight : ∀ ⦃i j⦄, g.graph.edge i j → (seed I H).name i ≠ (seed I H).name j →
      I.d i j ≤ prices (run I A l).periods (across i j) + 2*error I.vertices.length η) :
    let fs := (run I A l).periods
    2*cost I (paid I H g xs) + 4*prices fs (unit H anchors) ≤
      2*length I x y zs + 4*l*(rewardSet I (Prune.rest (members xs) (one v)) - reward I x y zs) +
      2*prices fs (across x y) - 2*slack I.d (I.vertices.flatMap us) x y zs +
      rounding I.vertices.length n η τ := by
  have a := middle_at_grid grid.here grid.pair grid.fixed grid.mesh grid.cover grid.diam ledger
  have dual := (ledger.comparison a.left x y zs (List.nil_sublist _)).spec.1
  have deg := grid.integral h w mk (fun D p out => (rules D).mpr ⟨p,out⟩) pos merged sub size
  dsimp only at deg ⊢
  rw [price_chain ledger,common_total ledger,ledger.met_eq] at deg
  have paidCost := edge_cost tight size a.nonneg
  have pay := debt a h incl rules
  rw [Strip.actual,Rat.mul_assoc 4 l]
  unfold rounding
  grind


end

end Mix

end Orienteering.Growth.Completion
