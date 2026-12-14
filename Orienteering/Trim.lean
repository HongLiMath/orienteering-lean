import Orienteering.Exterior

/-! Coordinate contraction in the vertex-deletion lemma. T is the
meeting time in the full instance. H is the height after deletion.
All lengths are rational and no absolute-value case is left implicit. -/
namespace Orienteering.Prune.Trim

def gap (x y : Rat) := if x ≤ y then y-x else x-y
def collapse (T H x : Rat) := if x ≤ T then x else if x ≤ H-T then T else x-H+2*T
def clip (T ρ x : Rat) :=
  if x ≤ 3*ρ then 0 else if x ≤ 2*T-3*ρ then x-3*ρ else 2*T-6*ρ
def coord (T H ρ x : Rat) := clip T ρ (collapse T H x)

theorem commute (x y : Rat) : gap x y = gap y x := by unfold gap; split <;> split <;> grind
theorem gap_nonneg (x y : Rat) : 0 ≤ gap x y := by unfold gap; split <;> grind

structure Range (T H ρ : Rat) : Prop where
  nonneg : 0 ≤ ρ
  height : 6*ρ < 2*T
  later : 2*T ≤ H

variable {T H ρ x y a b : Rat}

theorem contraction (h : Range T H ρ) (xy : x ≤ y) :
    collapse T H x ≤ collapse T H y ∧ collapse T H y - collapse T H x ≤ y-x := by
  have := h.later
  unfold collapse
  repeat (any_goals split)
  all_goals grind

theorem clipped (h : Range T H ρ) (xy : x ≤ y) :
    clip T ρ x ≤ clip T ρ y ∧ clip T ρ y - clip T ρ x ≤ y-x := by
  have := h.height
  unfold clip
  repeat (any_goals split)
  all_goals grind

theorem transformed (h : Range T H ρ) (xy : x ≤ y) :
    coord T H ρ x ≤ coord T H ρ y ∧ coord T H ρ y - coord T H ρ x ≤ y-x := by
  obtain ⟨l,r⟩ := contraction h xy
  obtain ⟨p,q⟩ := clipped h l
  exact ⟨p,Rat.le_trans q r⟩

theorem limits (h : Range T H ρ) :
    coord T H ρ 0 = 0 ∧ coord T H ρ H = 2*T-6*ρ ∧ coord T H ρ T = T-3*ρ := by
  obtain ⟨nn,lt,le⟩ := h
  have pos : 0 < T := by grind
  have right : collapse T H H = 2*T := by unfold collapse; split <;> grind
  unfold coord
  rw [right,collapse,if_pos (show 0 ≤ T by grind),collapse,if_pos Rat.le_refl]
  unfold clip
  repeat (any_goals split)
  all_goals grind

/-- A retained charged endpoint has x within 2ρ of an end and pays
at most ρ. A replaced endpoint starts at an end and pays at most 2ρ. -/
def Near (H ρ x a : Rat) :=
  a = 0 ∨ (0 ≤ a ∧ (x + a ≤ 3*ρ ∨ H-x + a ≤ 3*ρ))

theorem near_after (h : Range T H ρ) (n : Near H ρ x a) :
    Near (2*T) ρ (collapse T H x) a := by
  obtain ⟨nn,lt,le⟩ := h
  unfold Near at *
  unfold collapse
  split <;> (try split) <;> grind

theorem pay_left (h : Range T H ρ) (n : Near (2*T) ρ x a)
    (sep : clip T ρ x < clip T ρ y) : x+a-3*ρ ≤ clip T ρ x := by
  have := h.height
  unfold Near at n
  unfold clip at sep ⊢
  repeat (any_goals split at sep)
  all_goals (try split) <;> grind

theorem pay_right (h : Range T H ρ) (n : Near (2*T) ρ y b)
    (sep : clip T ρ x < clip T ρ y) : clip T ρ y ≤ y-b-3*ρ := by
  have := h.height
  unfold Near at n
  unfold clip at sep ⊢
  repeat (any_goals split at sep)
  all_goals (try split) <;> grind

theorem paid (h : Range T H ρ) (nx : Near H ρ x a) (ny : Near H ρ y b)
    (sep : coord T H ρ x < coord T H ρ y) :
    coord T H ρ y - coord T H ρ x + a + b ≤ gap x y := by
  have xy : x ≤ y := by
    apply Rat.not_lt.mp
    intro hrev
    have := (transformed h (show y ≤ x by grind)).1
    grind
  have le := pay_left h (near_after h nx) sep
  have ge := pay_right h (near_after h ny) sep
  have := (contraction h xy).2
  rw [gap,if_pos xy]
  unfold coord
  grind

/-- A second case covers edges charged by blocks containing both
endpoints. One endpoint is at the old middle and the other may have
been replaced by a permanent endpoint. -/
def Refined (T H ρ φ ψ : Rat) :=
  gap (collapse T H ψ) T ≤ gap φ T ∨
    (ψ = 0 ∧ φ ≤ ρ) ∨ (ψ = H ∧ 2*T-ρ ≤ φ)

theorem center (h : Range T H ρ) {φ ψ : Rat} (r : Refined T H ρ φ ψ) :
    gap (coord T H ρ ψ) (T-3*ρ) ≤ gap φ T := by
  obtain ⟨zero,top,mid⟩ := limits h
  have nn := h.nonneg
  have hi := h.height
  rcases r with ref | ⟨rfl,left⟩ | ⟨rfl,right⟩
  · rw [← mid]
    have ct : collapse T H T = T := by rw [collapse,if_pos Rat.le_refl]
    unfold coord
    rw [ct]
    apply Rat.le_trans _ ref
    by_cases le : collapse T H ψ ≤ T
    · obtain ⟨l,r⟩ := clipped h le
      rw [gap,if_pos l,gap,if_pos le]
      exact r
    · have ge : T ≤ collapse T H ψ := by grind
      obtain ⟨l,r⟩ := clipped h ge
      rw [commute,commute (collapse T H ψ),gap,if_pos l,gap,if_pos ge]
      exact r
  · rw [zero]
    unfold gap
    split <;> split <;> grind
  · rw [top]
    unfold gap
    split <;> split <;> grind

theorem middle (h : Range T H ρ) {φ ψ : Rat}
    (rx : Refined T H ρ φ x) (ry : Refined T H ρ ψ y) (m : φ = T ∨ ψ = T) :
    gap (coord T H ρ x) (coord T H ρ y) ≤ gap φ ψ := by
  have c := center h rx
  have d := center h ry
  have zero {p z : Rat} (g : gap p z ≤ gap T T) : p = z := by
    have eq : gap T T = T - T := if_pos Rat.le_refl
    rw [eq,gap] at g
    split at g <;> grind
  rcases m with m | m
  · subst φ
    rw [zero c,commute,commute T ψ]
    exact d
  · subst ψ
    rw [zero d]
    exact c

theorem edge (h : Range T H ρ) {φ ψ z : Rat} (pos : 0 ≤ z)
    (rx : Refined T H ρ φ x) (ry : Refined T H ρ ψ y)
    (estimate : φ = T ∨ ψ = T ∨ ∃ a b, Near H ρ x a ∧ Near H ρ y b ∧
      gap x y ≤ gap φ ψ + z + a + b) :
    gap (coord T H ρ x) (coord T H ρ y) ≤ gap φ ψ + z := by
  rcases estimate with left | right | ⟨a,b,nx,ny,le⟩
  · have := middle h rx ry (.inl left)
    grind
  · have := middle h rx ry (.inr right)
    grind
  · by_cases eq : coord T H ρ x = coord T H ρ y
    · have := gap_nonneg φ ψ
      rw [gap,if_pos (by grind)]
      grind
    by_cases lt : coord T H ρ x < coord T H ρ y
    · have := paid h nx ny lt
      rw [gap,if_pos (by grind)]
      grind
    · have := paid h ny nx (show coord T H ρ y < coord T H ρ x by grind)
      rw [commute y x] at this
      rw [gap,if_neg (by grind)]
      grind

end Orienteering.Prune.Trim

namespace Orienteering.Prune.Path
open DP Trim
variable {V : Type} {u v : V} {d : V → V → Rat} {ds levels : List (Atom V)}
    {outs : Pairs V}

/-- A local interface to the refinement analysis for the full instance
and its core. The levels encode the cuts of the transformed coordinate. -/
structure Coordinates (d : V → V → Rat) (ds levels : List (Atom V)) (u v : V)
    (outs : Pairs V) (T H ρ : Rat) (φ ψ : V → Rat) : Prop where
  range : Range T H ρ
  refined : ∀ x, Refined T H ρ (φ x) (ψ x)
  old : ∀ e ∈ outs, gap (φ e.1) (φ e.2) = load (ds.map (sepPart u v)) e
  bands : ∀ e ∈ outs, load levels e ≤ gap (coord T H ρ (ψ e.1)) (coord T H ρ (ψ e.2))
  residual : ∀ e ∈ outs, 0 ≤ unpaid d ds e
  price : ∀ e ∈ outs, φ e.1 = T ∨ φ e.2 = T ∨
    ∃ a b, Near H ρ (ψ e.1) a ∧ Near H ρ (ψ e.2) b ∧
      gap (ψ e.1) (ψ e.2) ≤ gap (φ e.1) (φ e.2) + unpaid d ds e + a + b

theorem Coordinates.dominated {T H ρ : Rat} {φ ψ : V → Rat}
    (h : Coordinates d ds levels u v outs T H ρ φ ψ) : Dominated d ds levels u v outs := by
  intro e he
  rw [← h.old e he]
  exact Rat.le_trans (h.bands e he) (Trim.edge h.range (h.residual e he)
    (h.refined _) (h.refined _) (h.price e he))

end Orienteering.Prune.Path
