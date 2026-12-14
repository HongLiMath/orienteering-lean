import Orienteering.TruncationIntegral
import Orienteering.TruncationPay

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


/-- The bill on a smallest common block contains the separating
price and the slack, with no charge for blocks surrounding X. -/
def trimCost (I : Instance V) (us : V → List (Atom V)) (fs : List (Frame V))
    (x y : V) (zs : List V) (fee ε : Rat) (n : Nat) :=
  2 * prices fs (across x y) - 2 * slack I.d (I.vertices.flatMap us) x y zs +
    4 * ((I.vertices.length : Rat) * fee) + (6*(n : Rat) + 8)*ε

theorem trimmed_cost {fee μ : Rat}
    (h : History I A l fs s) (g : History I A r gs q) (k : Ledger I A l fs s us)
    (fixed : A x = true) (y : V) (zs : List V)
    (eq : H = joint fs s gs q) (whole : H full)
    (loss : total (measured (lost H) us) I.vertices ≤ ε) (pos : 0 ≤ ε)
    (cut : Truncation H (vertices x y zs) B)
    (safe : Safe T x) (blocks : ∀ D, H D → T.block D)
    (rules : ∀ D, Piece fs H D → T.rule D)
    (al : Allocation I T (vertices x y zs) (sharedRows H us) μ fee)
    (keep : f.Retains H) (trace : Blocks T f.graph B M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w ε)
    (size : w.links.length ≤ n)
    (pt : Point T f.graph w.graph M (members xs) S v) :
    2 * cost I (w.induced xs) ≤ 2 * length I x y zs +
      4 * μ * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      trimCost I us fs x y zs fee ε n := by
  have dual := (k.comparison h x y zs (List.nil_sublist _)).spec.1
  have card : (w.induced xs).length ≤ n := Nat.le_trans (List.length_filter_le _ _) size
  have hx : vertices x y zs x := .head _
  have deg := trimmed_integral h g k fixed hx eq cut safe blocks rules keep trace conn root unique
    card loss pt
  have price := charge_edges tight xs
  have errorBound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr card) pos
  have pay := local_payment al (blocks _ cut.block) cut.sub hx safe trace pt
  have take := share_cost whole loss (members xs)
  have base := shared_price H us I (vertices x y zs)
  have chain := shared_chain H us I S v
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  unfold trimCost
  grind

theorem Middle.trimmed (u : Middle I A l r η ε fs s gs q us)
    (fixed : A x = true) (y : V) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (cut : Truncation (joint fs s gs q) (vertices x y zs) B)
    (keep : f.Retains (joint fs s gs q))
    (trace : Blocks (Wood.fitted u.left u.right keep) f.graph B M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w ε)
    (size : w.links.length ≤ n)
    (pt : Point (Wood.fitted u.left u.right keep) f.graph w.graph M (members xs) S v) :
    2 * cost I (w.induced xs) ≤ 2 * length I x y zs +
      4 * l * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      trimCost I us fs x y zs (charge I.vertices.length η) ε n := by
  have blocks := Wood.fitted_keeps u.left u.right keep
  exact trimmed_cost u.left u.right u.ledger fixed y zs rfl u.whole u.loss u.nonneg cut
    (Wood.fitted_safe u.left u.right keep fixed) blocks (fun _ d => Or.inl d)
    (u.alloc _ _ incl blocks (fun _ d => d)) keep trace conn root unique tight size pt

end

end Orienteering.Growth.Param
