import Orienteering.Increasing

namespace Orienteering.Grid
variable {V : Type} (I : Instance V)

/-- A list of ordered occurrences. No assumption of simplicity is needed. -/
def pairs : List V → List (V × V)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ pairs xs

def bad (a : V) (z : V × V) : Prop := 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2

def radii := I.vertices.flatMap fun x => I.vertices.map (I.d x)
theorem radius_count : (radii I).length ≤ I.vertices.length * I.vertices.length :=
  flat_bound (fun _ _ => by simp)

structure Maximum (a : V) (ps : List (V × V)) (R : Rat) : Prop where
  hit : ∃ z ∈ ps, bad I a z ∧ I.d z.1 z.2 = R
  bound : ∀ z ∈ ps, bad I a z → I.d z.1 z.2 ≤ R

theorem pick_radius (a : V) (ps : List (V × V)) :
    (∀ z ∈ ps, ¬bad I a z) ∨ ∃ R, Maximum I a ps R := by
  induction ps with
  | nil => left; simp
  | cons z ps ih =>
    by_cases hz : bad I a z
    · right
      rcases ih with none | ⟨R,⟨⟨w,wm,wb,we⟩,cap⟩⟩
      · refine ⟨_,⟨z,.head _,hz,rfl⟩,?_⟩
        intro y hy hb
        rcases List.mem_cons.mp hy with rfl | m
        · exact Rat.le_refl
        · exact (none y m hb).elim
      · by_cases lt : I.d z.1 z.2 ≤ R
        · refine ⟨R,⟨w,.tail _ wm,wb,we⟩,?_⟩
          exact List.forall_mem_cons.mpr ⟨fun _ => lt,cap⟩
        · refine ⟨_,⟨z,.head _,hz,rfl⟩,?_⟩
          exact List.forall_mem_cons.mpr ⟨fun _ => Rat.le_refl,
            fun x m b => Rat.le_trans (cap x m b) (by grind)⟩
    · rcases ih with none | ⟨R,⟨⟨w,wm,wb,we⟩,cap⟩⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨hz,none⟩)
      · exact .inr ⟨R,⟨w,.tail _ wm,wb,we⟩,List.forall_mem_cons.mpr
          ⟨fun b => (hz b).elim,cap⟩⟩

theorem Maximum.guessed {a : V} {ps : List (V × V)} {R : Rat} (h : Maximum I a ps R) :
    R ∈ radii I ∧ 0 < R := by
  obtain ⟨⟨x,y⟩,_,dev,rfl⟩ := h.hit
  refine ⟨List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩,?_⟩
  change 2*(I.d a y - I.d a x) < I.d x y at dev
  have := I.triangle a y x
  rw [I.symm y x] at this
  change 0 < I.d x y
  grind

theorem no_deviation (metric : ∀ u v, u ≠ v → 0 < I.d u v) (a x b : V)
    (xs : List V) (simple : (route x b xs).Nodup)
    (none : ∀ z ∈ pairs (route x b xs), ¬ bad I a z) : Forward I a x b xs := by
  induction xs generalizing x with
  | nil =>
    have ne : x ≠ b := by simpa [route] using simple
    have := metric _ _ ne
    have nb : ¬ (2*(I.d a b - I.d a x) < I.d x b) :=
      none (x,b) (by simp [route,pairs])
    rw [Forward]; grind
  | cons y ys ih =>
    change (x :: route y b ys).Nodup at simple
    have ⟨fresh,tail⟩ := List.nodup_cons.mp simple
    have ne : x ≠ y := by rintro rfl; exact fresh (.head _)
    have := metric _ _ ne
    have nb : ¬ (2*(I.d a y - I.d a x) < I.d x y) :=
      none (x,y) (by simp [route,pairs])
    refine ⟨by grind,ih y tail ?_⟩
    intro z hz
    exact none z (List.mem_append.mpr (.inr hz))

theorem projection {a x y : V} {R : Rat} (pos : 0 ≤ R)
    (h : bad I a (x,y) → I.d x y ≤ R) :
    I.d a x - I.d a y ≤ R ∧ (I.d x y ≤ R ∨ I.d x y ≤ 2*(I.d a y-I.d a x)) := by
  have tri := I.triangle a y x
  rw [I.symm y x] at tri
  have hn := I.nonneg x y
  change (2*(I.d a y-I.d a x) < I.d x y → I.d x y ≤ R) at h
  by_cases b : 2*(I.d a y-I.d a x) < I.d x y
  · have := h b
    grind
  · grind

def fee (a : V) (R : Rat) (x y : V) :=
  if 6*R < I.d a y - I.d a x then step I a x y else 0

def connectors (a : V) (R : Rat) (x b : V) : List V → Rat
  | [] => fee I a R x b
  | y::ys => fee I a R x y + connectors a R y b ys

theorem fee_nonneg (a : V) (R : Rat) (x y : V) : 0 ≤ fee I a R x y := by
  unfold fee
  split
  · exact step_nonneg I a x y
  · exact Rat.le_refl

theorem step_dichotomy {a x y : V} {R : Rat} (pos : 0 ≤ R)
    (h : bad I a (x,y) → I.d x y ≤ R) :
    step I a x y ≤ fee I a R x y ∨ step I a x y ≤ 6*R := by
  obtain ⟨back,short⟩ := projection I pos h
  unfold fee step
  split <;> grind

theorem all_steps {a x b : V} {R : Rat} (pos : 0 ≤ R)
    (xs : List V) (bound : ∀ z ∈ pairs (route x b xs), bad I a z → I.d z.1 z.2 ≤ R) :
    0 ≤ connectors I a R x b xs ∧
    ∀ k, connectors I a R x b xs ≤ k → 6*R ≤ k → Bounded I a k x b xs := by
  induction xs generalizing x with
  | nil =>
    have d := step_dichotomy I (x := x) (y := b) (a := a) pos
      (bound _ (by simp [route,pairs]))
    refine ⟨fee_nonneg I a R x b,?_⟩
    intro k u v
    rw [connectors] at u
    rw [Bounded]; grind
  | cons y ys ih =>
    have d := step_dichotomy I (x := x) (y := y) (a := a) pos
      (bound _ (by simp [route,pairs]))
    have := fee_nonneg I a R x y
    obtain ⟨nonneg,cap⟩ := ih (x := y) (fun z m => bound z (List.mem_append.mpr (.inr m)))
    rw [connectors]
    refine ⟨by grind,?_⟩
    intro k u v
    exact ⟨by grind, cap k (by grind) v⟩

theorem general_scale [DecidableEq V] {a b : V} {o : List V} {R : Rat}
    (simple : (route a b o).Nodup) (radius : Maximum I a (pairs (route a b o)) R) :
    ∃ h ∈ guesses I a, 0 ≤ h ∧ excess I a b o ≤ (size I : Rat)*h ∧
      DP.Margin h (2*excess I a b o - connectors I a R a b o - R/4) (excess I a b o) := by
  obtain ⟨h,hm,hp,_,_,hu,minimal⟩ := largest I a a b o
  have count := nodup_bound _ _ simple (fun {x} _ => I.complete x)
  simp only [route,List.length_cons,List.length_append,List.length_nil] at count
  have small : o.length + 1 ≤ size I := by unfold size; omega
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small) hp
  rw [I.diag,Rat.add_zero] at hu
  have pos := (Maximum.guessed I radius).2
  obtain ⟨nn,all⟩ := all_steps I (by grind) o radius.bound
  refine ⟨h,hm,hp,Rat.le_trans hu this,R,_,pos,nn,?_,?_⟩
  · have hz : 4*(R/4) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
    grind
  · by_cases le : connectors I a R a b o ≤ 6*R
    · have := minimal _ (all _ le Rat.le_refl)
      grind
    · exact .inl (minimal _ (all _ Rat.le_refl (by grind)))

end Orienteering.Grid
