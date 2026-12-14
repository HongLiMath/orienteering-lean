import Orienteering.GrowthMonotone

namespace Orienteering.Growth.Param

/-- In parametric search only the open range has a fixed execution prefix.
The endpoints have opposite answers and may have their own tie orders. -/
structure Range where
  low : Rat
  high : Rat

def In (w : Range) (x : Rat) := w.low < x ∧ x < w.high
instance (w : Range) (x : Rat) : Decidable (In w x) :=
  inferInstanceAs (Decidable (w.low < x ∧ x < w.high))

def Within (v w : Range) := w.low ≤ v.low ∧ v.high ≤ w.high

structure Brackets (test : Rat → Bool) (w : Range) : Prop where
  lt : w.low < w.high
  left : test w.low = false
  right : test w.high = true

def trim (test : Rat → Bool) (w : Range) (x : Rat) : Range :=
  if In w x then if test x then ⟨w.low,x⟩ else ⟨x,w.high⟩ else w

def narrow (test : Rat → Bool) (w : Range) : List Rat → Range
  | [] => w
  | r :: rs => narrow test (trim test w r) rs

variable {p : Rat → Bool} {w v b : Range} {x y : Rat}

theorem Within.trans (h : Within v w) (e : Within w b) : Within v b :=
  ⟨Rat.le_trans e.1 h.1,Rat.le_trans h.2 e.2⟩

theorem Within.inside (h : Within v w) (m : In v x) : In w x := by
  unfold Within at h
  unfold In at m ⊢
  grind

theorem trim_spec (h : Brackets p w) (x : Rat) :
    Brackets p (trim p w x) ∧ Within (trim p w x) w ∧ ¬In (trim p w x) x := by
  unfold trim
  split
  · next m =>
    split
    · next yes =>
      exact ⟨⟨m.1,h.left,yes⟩,⟨Rat.le_refl,by have := m.2; dsimp; grind⟩,fun hm => Rat.lt_irrefl hm.2⟩
    · next no =>
      exact ⟨⟨m.2,by simp at no; exact no,h.right⟩,⟨by have := m.1; dsimp; grind,Rat.le_refl⟩,
        fun hm => Rat.lt_irrefl hm.1⟩
  exact ⟨h,⟨Rat.le_refl,Rat.le_refl⟩,by assumption⟩

theorem narrow_spec (h : Brackets p w) (rs : List Rat) :
    Brackets p (narrow p w rs) ∧ Within (narrow p w rs) w ∧
    ∀ r ∈ rs, ¬In (narrow p w rs) r := by
  induction rs generalizing w with
  | nil => exact ⟨h,⟨Rat.le_refl,Rat.le_refl⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,t,d⟩ := trim_spec h x
    obtain ⟨e,small,avoids⟩ := ih a
    exact ⟨e,small.trans t,List.forall_mem_cons.mpr ⟨fun m => d (small.inside m),avoids⟩⟩

def firstPoint (w : Range) := (w.low+w.high)/2
def secondPoint (w : Range) := (firstPoint w+w.high)/2

theorem interior (h : w.low < w.high) :
    In w (firstPoint w) ∧ In w (secondPoint w) ∧ firstPoint w < secondPoint w := by
  have a : firstPoint w + firstPoint w = w.low+w.high := half _
  have b : secondPoint w + secondPoint w = firstPoint w+w.high := half _
  unfold In
  grind

def Linear (w : Range) (f : Rat → Rat) :=
  ∃ a b : Rat, ∀ z, In w z → f z = a*z + b

variable {f g : Rat → Rat}

theorem Linear.const (w : Range) (c : Rat) : Linear w (fun _ => c) :=
  ⟨0,c,fun z _ => by grind⟩

theorem Linear.restrict (a : Linear w f) (sub : Within v w) : Linear v f := by
  obtain ⟨m,b,h⟩ := a
  exact ⟨m,b,fun z p => h z (sub.inside p)⟩

theorem Linear.congr (a : Linear w f) (e : ∀ z, In w z → g z = f z) : Linear w g := by
  obtain ⟨m,b,h⟩ := a
  exact ⟨m,b,fun z p => (e z p).trans (h z p)⟩

theorem Linear.add (a : Linear w f) (b : Linear w g) :
    Linear w (fun z => f z + g z) := by
  obtain ⟨m,u,h⟩ := a
  obtain ⟨n,v,k⟩ := b
  exact ⟨m+n,u+v,fun z p => by dsimp only; rw [h z p,k z p]; grind⟩

theorem Linear.sub (a : Linear w f) (b : Linear w g) :
    Linear w (fun z => f z - g z) := by
  obtain ⟨m,u,h⟩ := a
  obtain ⟨n,v,k⟩ := b
  exact ⟨m-n,u-v,fun z p => by dsimp only; rw [h z p,k z p]; grind⟩

theorem Linear.halve (a : Linear w f) : Linear w (fun z => f z / 2) := by
  obtain ⟨m,u,h⟩ := a
  exact ⟨m/2,u/2,fun z p => by dsimp only; rw [h z p]; grind⟩

/-- A constant comparison may give an extraneous breakpoint. It never
requires a branch in the symbolic state. -/
def root (x y fx fy : Rat) := (y*fx-x*fy)/(fx-fy)

theorem root_zero {a b : Rat} (ne : x ≠ y) (nz : a ≠ 0) :
    a * root x y (a*x+b) (a*y+b) + b = 0 := by
  have diff : a*x+b - (a*y+b) ≠ 0 := by grind
  have eq : root x y (a*x+b) (a*y+b) * (a*x+b - (a*y+b)) =
      y*(a*x+b) - x*(a*y+b) := Rat.div_mul_cancel diff
  have prod : (a * root x y (a*x+b) (a*y+b) + b) * (x-y) = 0 := by grind
  exact (Rat.mul_eq_zero.mp prod).resolve_right (by grind)

theorem sign (a b r x y : Rat) (zero : a*r+b = 0) (side : (r < x ∧ r < y) ∨ (x < r ∧ y < r)) :
    a*x+b ≤ 0 ↔ a*y+b ≤ 0 := by
  have aux (j k : Rat) (lt : j < k) : (0 < a → a*j < a*k) ∧ (a < 0 → a*k < a*j) := by
    constructor
    · exact Rat.mul_lt_mul_of_pos_left lt
    intro n
    have := Rat.mul_lt_mul_of_pos_left lt (show 0 < -a by grind)
    grind
  by_cases e : a = 0
  · simp [e,Rat.zero_mul]
  rcases side with ⟨u,v⟩ | ⟨u,v⟩
  · have := aux _ _ u
    have := aux _ _ v
    by_cases pos : 0 < a <;> by_cases neg : a < 0 <;> grind
  · have := aux _ _ u
    have := aux _ _ v
    by_cases pos : 0 < a <;> by_cases neg : a < 0 <;> grind

theorem Linear.same (a : Linear w f) (h : w.low < w.high) (sub : Within v w)
    (avoid : ¬In v (root (firstPoint w) (secondPoint w) (f (firstPoint w)) (f (secondPoint w))))
    (mx : In v x) (my : In v y) : f x ≤ 0 ↔ f y ≤ 0 := by
  obtain ⟨m,b,eq⟩ := a
  obtain ⟨u,z,lt⟩ := interior h
  rw [eq x (sub.inside mx),eq y (sub.inside my)]
  by_cases zero : m = 0
  · simp [zero,Rat.zero_mul]
  rw [eq _ u,eq _ z] at avoid
  have e := root_zero (b := b) (Rat.ne_of_lt lt) zero
  exact sign _ _ _ _ _ e (by unfold In at avoid mx my; grind)

end Orienteering.Growth.Param
