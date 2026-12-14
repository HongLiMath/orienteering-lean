import Orienteering.BandGridWork

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {ws : List (List V)} {gain fee credit : Rat}

/-- The required saving is used only to analyze a fixed comparison.
Both cases of Affordable are enforced by the same route. -/
noncomputable def targetSaving (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V) :=
  open Classical in if Strip.Hit I a R (route x y xs) then R/3 else 0

def Shortfall (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (ws : List (List V)) :=
  ∀ w ∈ ws, reward I x y xs ≤ reward I x y w →
    2*length I x y xs < length I x y w + (I.d a y - I.d a x) + targetSaving I a R x y xs

theorem raw_shortfall (pos : 0 < R)
    (fail : ∀ w ∈ schedule I a R x y k, Affordable I a R x y xs w →
      reward I x y w < reward I x y xs) :
    let m := ticks I.vertices.length
    Shortfall I a R x y xs (survey I a x y (beta R) (beta_small pos).1 (m+1) m k) := by
  intro m w mw re
  have mem : tidy x y w ∈ schedule I a R x y k := by
    rw [schedule,dif_pos pos]; exact List.mem_map.mpr ⟨_,mw,rfl⟩
  apply Rat.not_le.mp
  intro le
  apply Rat.not_le.mpr (fail _ mem ?_) (Rat.le_trans re (tidy_reward I x y w))
  have shorter := shortcut_length I x y (tidy_sublist x y w)
  have third : R/3*3 = R := Rat.div_mul_cancel (by decide)
  clear fail
  unfold targetSaving at le
  split at le
  · exact ⟨by grind,fun _ => by grind⟩
  next no =>
    exact ⟨by grind,fun hit => False.elim (no hit)⟩

def Costly (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (lam gain fee credit : Rat) :=
  let g := Growth.run J A lam
  ∃ rows, Ledger J A lam g.periods g.last rows ∧
    gain/2 < targetSaving I a R x y xs + 4*lam*(credit - reward I x y xs) -
      2*slack J.d (J.vertices.flatMap rows) x y xs + fee

def Jump (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (lam : Rat) (H : List (V × V)) (gain fee : Rat) :=
  let g := Growth.run J A lam
  (∀ rule ∈ rules H g.periods,
    value J (larger J H g.periods rule) < reward I x y xs) ∨
  ∃ rows, Ledger J A lam g.periods g.last rows ∧
    gain/2 < targetSaving I a R x y xs + surcharge J rows g.periods x y xs + fee

theorem Shortfall.price (bad : Shortfall I a R x y xs ws)
    (high : reward I x y xs ≤ credit)
    (ord : Ordinary I a x y xs J A lam gain fee credit ws) :
    Costly I a R x y xs J A lam gain fee credit := by
  obtain ⟨rows,l,w,m,re,le⟩ := ord
  have fail := bad w m (Rat.le_trans high re)
  exact ⟨rows,l,by grind⟩

theorem Shortfall.jump (bad : Shortfall I a R x y xs ws)
    (low : value J (Growth.Completion.keep J es (Growth.run J A lam).periods) < reward I x y xs)
    (cov : Covered I a x y xs J A lam es gain fee ws) :
    Jump I a R x y xs J A lam es gain fee := by
  obtain ⟨rows,l,pick⟩ := cov
  by_cases no : ∀ rule ∈ rules es (Growth.run J A lam).periods,
      value J (larger J es (Growth.run J A lam).periods rule) < reward I x y xs
  · exact .inl no
  right
  refine ⟨rows,l,?_⟩
  apply Classical.byContradiction
  intro small
  apply no
  intro rule mem
  apply Rat.not_le.mp
  intro high
  obtain ⟨w,m,re,le⟩ := pick rule mem _ low high
  have fail := bad w m re
  rw [show reward I x y xs - reward I x y xs = 0 by grind,Rat.mul_zero] at le
  grind

end Orienteering.Discount.Carve.Band.Boundary
