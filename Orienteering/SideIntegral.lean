import Orienteering.InsidePath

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

theorem side_rate (hist : History I A l fs s)
    (fixed : A x = true) (xx : X x)
    (cut : Truncation H X B) (small : Block fs s C) (sub : Prune.Sub C B) (safe : Safe T x)
    (blocks : ∀ D, Block fs s D → T.block D) (rules : ∀ D, Rule fs D → T.rule D)
    (trace : Blocks T (graph fs) C M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (size : (surviving fs xs).length ≤ n)
    (p : Point T (graph fs) (graph fs) M (members xs) S v) (m : z ∈ fs) :
    period z.before z.move.1 (fun D => count D (surviving fs xs)) +
      2 * period z.before z.move.1 (onChain S v) + 2 * period z.before z.move.1 (surrounds X) ≤
      2 * period z.before z.move.1 (met (members xs)) +
      2 * ((n : Rat) + 1) * period z.before z.move.1 (weightOf (lost H)) := by
  have a := hist.snapshot m
  have upper := common_le _ a.delay z.before (F := members xs) root xx
  by_cases good : SharedActive H z.before (members xs)
  · have hit : ∀ e ∈ surviving fs xs, members xs e.1 ∧ members xs e.2 :=
      fun _ m => by unfold members; exact of_decide_eq_true (List.mem_filter.mp m).2
    have pos : 0 ≤ 2 * ((n : Rat) + 1) := by
      have : 0 ≤ (n : Rat) := Rat.natCast_nonneg
      grind
    have low := Rat.mul_nonneg pos (lost_pos z.before a.delay H)
    by_cases late : Prune.Sub X (z.before.cell x)
    · have bd := cut.least _ (root_shared a.sound fixed root good) late
      obtain ⟨zero,off⟩ := after_truncation z.move.1
        (fun _ u => bd (sub (trace.sub (p.retained u)))) p.live (safe p.rule) hit
      grind
    rw [common_none _ late xx]
    have old := group_selected (w := historyTree fs s) hist fixed conn root hist.norepeat m
    have part : Partition T (graph fs) (members xs)
        (groups z.before (members xs) true) (groups z.before (members xs) false)
        (crossing z.before (surviving fs xs)) :=
      ⟨old.nonempty,old.distinct,old.apart,fun _ d => blocks _ (old.blocks _ d),
        fun _ d => rules _ (old.rules _ d),old.edges,old.crossing,old.boundary⟩
    have deg := p.degree part (by
      intro D d
      have t : Block fs s D := old.blocks D d
      exact trace.connected
        (inside_connected (T := hist.hierarchy) small t (hist.subtree small) (hist.subtree t)))
    rw [degree_rate _ _ (members xs) _ hit,chain_rate a.sound _ p.live,met_rate]
    have ub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr deg) a.delay
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
    grind
  have wait := lost_delay hist m good
  have raw := raw_rate a.sound a.delay (surviving fs xs)
  have card := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) a.delay
  have grow := Rat.mul_le_mul_of_nonneg_left wait
    (show 0 ≤ (n : Rat) + 1 by have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind)
  have chain : period z.before z.move.1 (onChain S v) ≤ z.move.1 := by
    rw [chain_rate a.sound _ p.live]
    have := a.delay
    unfold chainUnit; split <;> grind
  grind

theorem side_integral {n : Nat}
    (hist : History I A l fs s) (lf : Ledger I A l fs s us)
    (fixed : A x = true) (xx : X x)
    (cut : Truncation H X B) (small : Block fs s C) (sub : Prune.Sub C B) (safe : Safe T x)
    (blocks : ∀ D, Block fs s D → T.block D) (rules : ∀ D, Rule fs D → T.rule D)
    (trace : Blocks T (graph fs) C M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (size : (surviving fs xs).length ≤ n)
    (loss : total (measured (lost H) us) I.vertices ≤ ε)
    (p : Point T (graph fs) (graph fs) M (members xs) S v) :
    prices fs (fun D => count D (surviving fs xs)) + 2 * chainPrice I us S v +
      2 * total (common X) (I.vertices.flatMap us) ≤
      2 * priceOn I us (members xs) + 2 * ((n : Rat) + 1) * ε := by
  let mult := 2 * ((n : Rat) + 1)
  have pos : 0 ≤ mult := by
    have : 0 ≤ (n : Rat) := Rat.natCast_nonneg
    unfold mult; grind
  have rate (z : Frame V) (m : z ∈ fs) :
      period z.before z.move.1 (fun D => count D (surviving fs xs)) +
      2 * period z.before z.move.1 (onChain S v) + 2 * period z.before z.move.1 (surrounds X) ≤
      2 * period z.before z.move.1 (met (members xs)) +
      mult * period z.before z.move.1 (weightOf (lost H)) := by
    exact side_rate hist fixed xx cut small sub safe blocks rules trace conn root size p m
  rw [measured_sum lf] at loss
  rw [← price_chain lf,← lf.met_eq,← common_total lf]
  refine Rat.le_trans (b := 2 * prices fs (met (members xs)) +
    mult * prices fs (weightOf (lost H))) ?_ ?_
  · clear loss hist lf rules small blocks trace p conn size
    generalize surviving fs xs = es at rate ⊢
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
