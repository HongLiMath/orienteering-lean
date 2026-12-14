import Orienteering.SplitDegree
import Orienteering.SplitLoss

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


/-- An unshared active cell pays for the entire duration of its frame.
Otherwise the maximal common subblocks of the idle cells suffice. -/
theorem split_integral {n : Nat}
    (hist : History I A l fs s) (other : History I A r gs q) (lf : Ledger I A l fs s us)
    (fixed : A x = true) (eq : H = joint fs s gs q)
    (blocks : ∀ D, H D → T.block D) (rules : ∀ D, Piece fs H D → T.rule D)
    (keep : f.Retains H) (trace : Blocks T f.graph full M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (size : (w.induced xs).length ≤ n)
    (loss : total (measured (lost H) us) I.vertices ≤ ε)
    (p : Point T f.graph w.graph M (members xs) S v) :
    prices fs (fun D => count D (w.induced xs)) + 2 * chainPrice I us S v ≤
      2 * priceOn I us (members xs) + 2 * ((n : Rat) + 1) * ε := by
  let mult := 2 * ((n : Rat) + 1)
  have pos : 0 ≤ mult := by
    have : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    unfold mult; grind
  have rate (z : Frame V) (m : z ∈ fs) :
      period z.before z.move.1 (fun D => count D (w.induced xs)) +
      2 * period z.before z.move.1 (onChain S v) ≤
      2 * period z.before z.move.1 (met (members xs)) +
      mult * period z.before z.move.1 (weightOf (lost H)) := by
    have a := hist.snapshot m
    by_cases good : SharedActive H z.before (members xs)
    · have low := Rat.mul_nonneg pos (lost_pos z.before a.delay H)
      have := split_rate hist other fixed eq blocks rules keep trace conn root unique p m good
      grind
    exact rough_rate a.sound a.delay p.live _ size S (lost_delay hist m good)
  rw [measured_sum lf] at loss
  rw [← price_chain lf,← lf.met_eq]
  refine Rat.le_trans (b := 2 * prices fs (met (members xs)) +
    mult * prices fs (weightOf (lost H))) ?_ ?_
  · clear loss hist other lf eq rules
    unfold prices
    induction fs with
    | nil => simp [total]; grind
    | cons z zs ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp rate
      have := ih b
      simp only [total]
      grind
  have h := Rat.mul_le_mul_of_nonneg_left loss pos
  unfold mult at *
  grind

end

end Orienteering.Growth.Param
