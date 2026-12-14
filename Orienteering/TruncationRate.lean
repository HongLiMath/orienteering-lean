import Orienteering.Truncation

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


omit [DecidableEq V] in
theorem inside_connected {E : Prune.Graph V}
    (b : T.block B) (d : T.block D) (cb : Connected E full B) (cd : Connected E full D) :
    Connected E B D := by
  intro C i j bi di bj dj ci nj
  rcases T.nested b d with sub | sub | apart
  · obtain ⟨u,v,⟨_,_,a,h,e⟩,bu,bv⟩ := cb C i j trivial bi trivial bj ci nj
    exact ⟨u,v,⟨bu,bv,a,h,e⟩,sub bu,sub bv⟩
  · obtain ⟨u,v,⟨_,_,a,h,e⟩,du,dv⟩ := cd C i j trivial di trivial dj ci nj
    exact ⟨u,v,⟨sub du,sub dv,a,h,e⟩,du,dv⟩
  exact (apart bi di).elim

theorem root_shared (a : Sound I A b) (fixed : A x = true) (root : F x)
    (good : SharedActive H b F) : H (b.cell x) := by
  apply good
  have eq : b.cell x = b.cell (b.rep x) := by funext u; simp only [State.cell,a.root _ (a.listed x)]
  have on : b.active (b.rep x) := by
    unfold State.active
    rw [a.root _ (a.listed x)]
    exact always_active a fixed
  exact in_groups.mpr ⟨_,a.listed x,⟨x,root,Eq.symm (a.root _ (a.listed x))⟩,by simp [on],eq⟩

/-- After the truncation block forms, no selected edge crosses a
growing cell, and the next leaf's chain is no longer growing. -/
theorem after_truncation (t : Rat) (inside : Prune.Sub F (b.cell x)) (live : F v)
    (avoid : ¬ S x) (kept : ∀ e ∈ es, F e.1 ∧ F e.2) :
    period b t (fun D => count D es) = 0 ∧ period b t (onChain S v) = 0 := by
  constructor
  · refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro u _
    have eq : count (b.cell u) es = 0 := by
      refine Eq.trans (congr_total _ ?_) (sum_zero _)
      intro e m
      have same : b.rep e.1 = b.rep e.2 :=
        Eq.trans (inside (kept _ m).1) (Eq.symm (inside (kept _ m).2))
      simp [indicator,State.cell,same]
    simp only [eq,Rat.zero_mul]
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro u _
  have no : ¬ (Prune.Sub (b.cell u) S ∧ b.cell u v) :=
    fun h => avoid (h.1 (Eq.trans (Eq.symm (inside live)) h.2))
  rw [onChain,if_neg no,Rat.zero_mul]

theorem trimmed_rate (hist : History I A l fs s) (other : History I A r gs q)
    (fixed : A x = true) (xx : X x) (eq : H = joint fs s gs q)
    (cut : Truncation H X B) (safe : Safe T x)
    (blocks : ∀ D, H D → T.block D) (rules : ∀ D, Piece fs H D → T.rule D)
    (keep : f.Retains H) (trace : Blocks T f.graph B M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (size : (w.induced xs).length ≤ n)
    (p : Point T f.graph w.graph M (members xs) S v) (m : z ∈ fs) :
    period z.before z.move.1 (fun D => count D (w.induced xs)) +
      2 * period z.before z.move.1 (onChain S v) + 2 * period z.before z.move.1 (surrounds X) ≤
      2 * period z.before z.move.1 (met (members xs)) +
      2 * ((n : Rat) + 1) * period z.before z.move.1 (weightOf (lost H)) := by
  have a := hist.snapshot m
  have upper := common_le _ a.delay z.before (F := members xs) root xx
  by_cases good : SharedActive H z.before (members xs)
  · have hit : ∀ e ∈ w.induced xs, members xs e.1 ∧ members xs e.2 :=
      fun _ m => by unfold members; exact of_decide_eq_true (List.mem_filter.mp m).2
    have pos : 0 ≤ 2 * ((n : Rat) + 1) := by
      have : 0 ≤ (n : Rat) := Rat.natCast_nonneg
      grind
    have low := Rat.mul_nonneg pos (lost_pos z.before a.delay H)
    by_cases late : Prune.Sub X (z.before.cell x)
    · have sub := cut.least _ (root_shared a.sound fixed root good) late
      obtain ⟨zero,off⟩ := after_truncation z.move.1
        (fun _ u => sub (trace.sub (p.retained u))) p.live (safe p.rule) hit
      grind
    rw [common_none _ late xx]
    obtain ⟨ds,d⟩ := split_exists a.sound hist other eq good
    have part := split_partition hist fixed blocks rules conn root unique m d
    have deg := p.degree part (fun D e => trace.connected
      (inside_connected (blocks _ cut.block) (blocks _ (d.shared D e))
        (keep cut.block) (keep (d.shared D e))))
    rw [boundary_rate d _ hit,chain_rate a.sound _ p.live,met_rate]
    have ub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr deg) a.delay
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
    grind
  have wait := lost_delay hist m good
  have raw := raw_rate a.sound a.delay (w.induced xs)
  have card := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) a.delay
  have grow := Rat.mul_le_mul_of_nonneg_left wait
    (show 0 ≤ (n : Rat) + 1 by have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind)
  have chain : period z.before z.move.1 (onChain S v) ≤ z.move.1 := by
    rw [chain_rate a.sound _ p.live]
    have := a.delay
    unfold chainUnit; split <;> grind
  grind

end

end Orienteering.Growth.Param
