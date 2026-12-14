import Orienteering.SplitCross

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


theorem proper_at (hist : History I A l fs s) (m : z ∈ fs) (v : V) :
    z.before.cell v ≠ full := by
  induction hist with
  | beginRun => contradiction
  | @event fs s o prev ok ih =>
    rcases List.mem_append.mp m with old | cur
    · exact ih old
    have := List.eq_of_mem_singleton cur
    subst z
    obtain ⟨y,ne⟩ := other prev.sound ok v
    exact fun eq => ne (Eq.symm (show s.cell v y from eq.symm ▸ (show full y from trivial)))

theorem lost_pos (b : State V) {t : Rat} (delay : 0 ≤ t) (H : Region V → Prop) :
    0 ≤ period b t (weightOf (lost H)) := by
  apply total_nonneg
  intro u _
  unfold weightOf State.increase
  split <;> split <;> grind

theorem lost_delay (hist : History I A l fs s) (m : z ∈ fs)
    (bad : ¬ SharedActive H z.before F) :
    z.move.1 ≤ period z.before z.move.1 (weightOf (lost H)) := by
  have hit : ∃ D ∈ groups z.before F true, ¬ H D := by
    exact Classical.byContradiction fun no => bad fun D d =>
      Classical.byContradiction fun e => no ⟨D,d,e⟩
  obtain ⟨D,d,no⟩ := hit
  obtain ⟨u,mu,_,live,rfl⟩ := in_groups.mp d
  have e : lost H (z.before.cell u) := ⟨no,proper_at hist m u⟩
  unfold period
  refine Rat.le_trans ?_ (one_le _ ?_ mu)
  · rw [weightOf,if_pos e,State.increase,if_pos (live.mpr rfl),Rat.one_mul]
    exact Rat.le_refl
  intro i _
  have := (hist.snapshot m).delay
  unfold weightOf State.increase
  split <;> split <;> grind

theorem raw_rate (a : Sound I A b) {t : Rat} (delay : 0 ≤ t) (es : Pairs V) :
    period b t (fun D => count D es) ≤ 2 * (es.length : Rat) * t := by
  rw [incidence_swap]
  induction es with
  | nil => simp [total,Rat.mul_zero,Rat.zero_mul,Rat.le_refl]
  | cons e es ih =>
    have c : period b t (across e.1 e.2) ≤ 2*t := by
      rw [edge_period a]
      unfold State.increase
      split <;> (try split) <;> (try split) <;> grind
    rw [total,List.length_cons,Rat.natCast_add]
    grind

theorem rough_rate {n : Nat} (a : Sound I A b) {t : Rat} (delay : 0 ≤ t)
    (live : F v) (es : Pairs V) (size : es.length ≤ n) (S : Region V)
    (bad : t ≤ period b t (weightOf (lost H))) :
    period b t (fun D => count D es) + 2 * period b t (onChain S v) ≤
    2 * period b t (met F) + 2 * ((n : Rat) + 1) * period b t (weightOf (lost H)) := by
  have c := raw_rate a delay es
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) delay
  have e := Rat.mul_le_mul_of_nonneg_left bad
    (show 0 ≤ (n : Rat) + 1 by have : 0 ≤ (n : Rat) := Rat.natCast_nonneg; grind)
  have g : 0 ≤ period b t (met F) := by
    rw [met_rate]
    exact Rat.mul_nonneg Rat.natCast_nonneg delay
  have k : period b t (onChain S v) ≤ t := by
    rw [chain_rate a _ live]
    unfold chainUnit
    split <;> grind
  grind

end

end Orienteering.Growth.Param
