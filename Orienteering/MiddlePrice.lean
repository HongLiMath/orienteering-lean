import Orienteering.SplitIntegral
import Orienteering.SplitRows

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

variable {w f : Wood V} {n i j : Nat} {vs : List V} {Z : Region V} {a : V}


/-- Conditions shared by every tree in one exchange sequence. -/
structure Middle (I : Instance V) (A : V → Bool) (l r η ε : Rat)
    (fs : List (Frame V)) (s : State V) (gs : List (Frame V)) (q : State V)
    (us : V → List (Atom V)) : Prop where
  left : History I A l fs s
  right : History I A r gs q
  ledger : Ledger I A l fs s us
  whole : joint fs s gs q full
  nonneg : 0 ≤ ε
  loss : total (measured (lost (joint fs s gs q)) us) I.vertices ≤ ε
  alloc : ∀ (T : Hierarchy V) (X : Region V), (∀ v, A v = true → X v) →
    (∀ D, joint fs s gs q D → T.block D) →
    (∀ D, T.rule D → pieces fs gs (joint fs s gs q) D) →
    Allocation I T X (sharedRows (joint fs s gs q) us) l (charge I.vertices.length η)

theorem middle_at_grid (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : limit ≤ (m : Rat)*η)
    (diam : ∀ z, I.d x z ≤ limit)
    (k : Ledger I A l (run I A l).periods (run I A l).last us) :
    Middle I A l r η (2 * error I.vertices.length η)
      (run I A l).periods (run I A l).last (run I A r).periods (run I A r).last us := by
  have gap := local_gap here pair
  have pos := Rat.le_trans gap.low gap.order
  have h := (record I A gap.low).1
  have g := (record I A pos).1
  obtain ⟨ws,p⟩ := g.ledger
  have whole {t : Rat} (lo : 0 ≤ t) : Block (run I A t).periods (run I A t).last full := by
    have eq : (run I A t).last.cell x = full :=
      funext fun v => propext (iff_of_true (connected I lo fixed v) trivial)
    exact .inr ⟨x,eq.symm⟩
  refine ⟨h,g,k,⟨whole gap.low,whole pos⟩,Rat.mul_nonneg (by decide) (error_pos _ mesh),
    lost_bound k p (fun _ => Iff.rfl) ?_,?_⟩
  · exact fun _ w => endpoint_prices here pair fixed mesh (fun v => Rat.le_trans (diam v) cover) w
  intro T X incl blocks rules
  exact (both_allocations here pair fixed mesh cover diam incl k p rfl blocks rules).1

namespace Middle

def budget (I : Instance V) (us : V → List (Atom V)) (fs : List (Frame V))
    (x y : V) (zs : List V) (η ε : Rat) (n : Nat) :=
  Addition.budget I us fs x y zs η + (6*(n : Rat) + 8)*ε

variable (u : Middle I A l r η ε fs s gs q us)

theorem cost_bound (fixed : A x = true) (y : V) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (keep : f.Retains (joint fs s gs q))
    (trace : Blocks (Wood.fitted u.left u.right keep) f.graph full M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w ε)
    (size : w.links.length ≤ n)
    (pt : Point (Wood.fitted u.left u.right keep) f.graph w.graph M (members xs) S v) :
    2 * cost I (w.induced xs) ≤ 2 * length I x y zs +
      4 * l * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
        budget I us fs x y zs η ε n := by
  have dual := (u.ledger.comparison u.left x y zs (List.nil_sublist _)).spec.1
  have card : (w.induced xs).length ≤ n := Nat.le_trans (List.length_filter_le _ _) size
  have blocks := Wood.fitted_keeps u.left u.right keep
  have deg := split_integral u.left u.right u.ledger fixed rfl blocks
    (fun _ d => Or.inl d) keep trace conn root unique card u.loss pt
  have price := charge_edges tight xs
  have errorBound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr card) u.nonneg
  have al := u.alloc _ (vertices x y zs) incl blocks (fun _ d => d)
  have pay := payment pt al (by
    intro z
    by_cases m : M z
    · exact .inl m
    exact .inr (.inl (trace.cover trivial m)))
  have take := share_cost u.whole u.loss (members xs)
  have base := shared_price (joint fs s gs q) us I (vertices x y zs)
  have chain := shared_chain (joint fs s gs q) us I S v
  rw [Strip.actual,Rat.mul_assoc 4 l]
  unfold budget Addition.budget surcharge
  grind

end Middle

end

end Orienteering.Growth.Param
