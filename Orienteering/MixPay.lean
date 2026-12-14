import Orienteering.MixTotal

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


variable {R : Hierarchy V}

section
omit [DecidableEq V]

/-- The hierarchy used to divide prices need not be the hierarchy
used for peeling. They must have the same rules and agree on the
charged cells lying inside those rules. -/
theorem transfer (p : Point T E G M F S v) (alloc : Allocation I R X us l ε)
    (prior : ∀ w, M w ∨ Covered R M w ∨ (us w = [] ∧ ¬ X w))
    (same : ∀ D, T.rule D ↔ R.rule D)
    (within : ∀ z, ∀ d ∈ us z, ∀ D, T.rule D → Prune.Sub d.cell D → T.block d.cell) :
    priceOn I us F - priceOn I us X ≤
      l * (rewardSet I (Prune.rest F (one v)) - rewardSet I X) +
        chainPrice I us S v + (I.vertices.length : Rat) * ε := by
  have lost : ∀ z, M z ∨ Covered R M z → ¬ Prune.rest F (one v) z →
      ∃ D, R.rule D ∧ D z ∧ ∀ d ∈ us z, Prune.Sub d.cell D → Prune.paid F d ≤ chainPay S v d := by
    intro z mz gone
    have old : M z ∨ Covered T M z := by
      rcases mz with m | ⟨D,r,dz,a⟩
      · exact .inl m
      exact .inr ⟨D,(same _).mpr r,dz,a⟩
    obtain ⟨D,r,dz,chain⟩ := cover_payment p old gone
    refine ⟨D,(same _).mp r,dz,?_⟩
    intro d hd sub
    unfold Prune.paid
    split
    · next hit =>
      have bl := within z d hd D r sub
      rw [chainPay,if_pos (chain d.cell bl (alloc.owner z d hd).2 sub hit)]
      exact Rat.le_refl
    exact lower_chain S v d
  have per := row_comparison alloc prior (K := Prune.rest F (one v)) (F := F)
    (fun _ h => h.1) (chainPay S v) (lower_chain S v) lost
  unfold priceOn rewardSet chainPrice
  generalize I.vertices = vs
  induction vs with
  | nil => simp only [total,List.length_nil]; grind
  | cons z vs ih =>
    have hz := per z
    simp only [total,List.length_cons,Rat.natCast_add]
    have eq (a b c d : Rat) : l * ((a+b) - (c+d)) = l * (a-c) + l * (b-d) := by grind
    rw [eq,Rat.add_mul]
    grind

theorem payment (p : Point T E G M F S v)
    (alloc : Allocation I R X (sharedRows J us) l ε)
    (block : R.block B) (sub : Prune.Sub X B) (xx : X x) (safe : Safe R x)
    (trace : Blocks T E B M) (same : ∀ D, T.rule D ↔ R.rule D)
    (avoid : ∀ D, T.rule D → ¬ hits (onPath H) D)
    (blocks : ∀ D, J D → Closed H D → T.block D) :
    priceOn I (sharedRows J us) F - priceOn I (sharedRows J us) X ≤
      l * (rewardSet I (Prune.rest F (one v)) - rewardSet I X) +
        chainPrice I (sharedRows J us) S v + (I.vertices.length : Rat) * ε := by
  have near := local_allocation alloc block sub safe xx
  have pay := transfer p near (by
    intro z
    by_cases m : M z
    · exact .inl m
    by_cases b : B z
    · obtain ⟨D,r,dz,out⟩ := trace.cover b m
      exact .inr (.inl ⟨D,(same _).mp r,dz,out⟩)
    exact .inr (.inr ⟨if_neg b,fun x => b (sub x)⟩)) same (by
      intro z d m D r k
      have active : J d.cell := by
        unfold localRows at m
        split at m
        · exact of_decide_eq_true (List.mem_filter.mp m).2
        contradiction
      exact blocks _ active (Closed.outside (by
        rintro ⟨w,e,dw⟩
        exact avoid D r ⟨w,e,k dw⟩)))
  have le := local_diff (F := F) alloc block sub xx (fun _ a => trace.sub (p.retained a))
  have ch := local_chain I B (sharedRows J us) S v
  grind

end


end

end Mix

end Orienteering.Growth.Completion
