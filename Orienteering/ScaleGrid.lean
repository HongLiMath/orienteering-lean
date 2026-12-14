import Orienteering.Main

/-! Section 2. Computing candidate scales from pairs of original vertices,
including the case of zero excess. -/
namespace Orienteering.Grid
variable {V : Type} (I : Instance V)

/-- A finite, executable ceiling on the range actually used by the table. -/
def up (μ c : Rat) : Nat → Nat
  | 0 => 0
  | k+1 => if c ≤ (k : Rat) * μ then up μ c k else k+1

theorem up_spec {μ c : Rat} (pos : 0 ≤ μ) (low : 0 ≤ c) (k : Nat)
    (high : c ≤ (k : Rat) * μ) :
    c ≤ (up μ c k : Rat) * μ ∧ (up μ c k : Rat) * μ ≤ c + μ ∧
      (μ = 0 → up μ c k = 0) ∧ up μ c k ≤ k := by
  induction k with
  | zero => simp only [up]; grind
  | succ k ih =>
    rw [up]
    split
    · next h =>
      obtain ⟨a,b,d,e⟩ := ih h
      exact ⟨a,b,d,Nat.le_succ_of_le e⟩
    · next h =>
      refine ⟨high, ?_, ?_, Nat.le_refl _⟩
      · rw [Rat.natCast_add, Rat.add_mul]
        grind
      · intro hz
        rw [hz, Rat.mul_zero] at high h
        contradiction

def step (a x y : V) := I.d x y + I.d a x - I.d a y
theorem step_nonneg (a x y : V) : 0 ≤ step I a x y := by
  have := I.triangle a x y
  unfold step
  grind

def guesses (a : V) := I.vertices.flatMap fun x => I.vertices.map (step I a x)
theorem guess_count (a : V) : (guesses I a).length ≤ I.vertices.length * I.vertices.length :=
  flat_bound (fun _ _ => by simp)

theorem guess_mem (a x y : V) : step I a x y ∈ guesses I a :=
  List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩

def Bounded (a : V) (h : Rat) (x b : V) : List V → Prop
  | [] => step I a x b ≤ h
  | y::ys => step I a x y ≤ h ∧ Bounded a h y b ys

theorem Bounded.weaken {a x b : V} {h h' : Rat} {xs : List V}
    (ok : Bounded I a h x b xs) (le : h ≤ h') : Bounded I a h' x b xs := by
  induction xs generalizing x with
  | nil => exact Rat.le_trans ok le
  | cons y ys ih =>
    rw [Bounded] at ok ⊢
    exact ⟨Rat.le_trans ok.1 le, ih ok.2⟩

theorem largest (a x b : V) (xs : List V) :
    ∃ h ∈ guesses I a, 0 ≤ h ∧ Bounded I a h x b xs ∧
      h ≤ length I x b xs + I.d a x - I.d a b ∧
      length I x b xs + I.d a x - I.d a b ≤ ((xs.length + 1 : Nat) : Rat) * h ∧
      ∀ k, Bounded I a k x b xs → h ≤ k := by
  induction xs generalizing x with
  | nil =>
    refine ⟨_,guess_mem I a x b, step_nonneg I a x b, Rat.le_refl, Rat.le_refl, ?_, fun _ k => k⟩
    simp only [List.length_nil, length, step]
    grind
  | cons y ys ih =>
    obtain ⟨h,hm,hp,hb,hl,hu,minimal⟩ := ih y
    have p := step_nonneg I a x y
    have sum : length I x b (y::ys) + I.d a x - I.d a b =
        step I a x y + (length I y b ys + I.d a y - I.d a b) := by
      rw [length, step]
      grind
    rw [sum,List.length_cons]
    by_cases hs : step I a x y ≤ h
    · refine ⟨_,hm,hp,⟨hs,hb⟩,by grind,?_,fun k ok => minimal k (show Bounded I a k x b (y::ys) from ok).2⟩
      rw [Rat.natCast_add, Rat.add_mul]
      grind
    · have hg : h ≤ step I a x y := by grind
      have le := Rat.mul_le_mul_of_nonneg_left hg (Rat.natCast_nonneg (a := ys.length+1))
      refine ⟨_,guess_mem I a x y,p,⟨Rat.le_refl, Bounded.weaken I hb hg⟩,by grind,?_,fun _ ok => ok.1⟩
      rw [Rat.natCast_add, Rat.add_mul]
      grind

def size := I.vertices.length + 1
def cap := 256 * size I * size I
def unit (h : Rat) := h / (128 * (size I : Rat))

theorem factor : 0 < 128 * (size I : Rat) := by
  apply Rat.mul_pos (by decide)
  exact Rat.natCast_lt_natCast.mpr (Nat.succ_pos I.vertices.length)

theorem unit_eq (h : Rat) : 128 * (size I : Rat) * unit I h = h := by
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (factor I))

theorem unit_pos {h : Rat} (hp : 0 ≤ h) : 0 ≤ unit I h := by
  apply Rat.not_lt.mp
  intro hn
  have := Rat.mul_lt_mul_of_pos_right hn (factor I)
  rw [Rat.mul_comm (unit I h),unit_eq,Rat.zero_mul] at this
  exact Rat.not_le.mpr this hp

theorem fits {h : Rat} (hp : 0 ≤ h) : h ≤ (cap I : Rat) * unit I h := by
  have le : ((1 : Nat) : Rat) ≤ (size I : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos _)
  have := Rat.mul_le_mul_of_nonneg_right le hp
  have eq : (cap I : Rat) * unit I h = 2 * ((size I : Rat) * h) := by
    unfold cap
    rw [Rat.natCast_mul,Rat.natCast_mul]
    conv => rhs; rw [← unit_eq I h]
    grind
  grind

theorem path_scale [DecidableEq V] (a b : V) (xs : List V) (simple : (route a b xs).Nodup) :
    ∃ h ∈ guesses I a, 0 ≤ h ∧ Bounded I a h a b xs ∧
      h ≤ excess I a b xs ∧ excess I a b xs ≤ (size I : Rat) * h ∧
      xs.length + 1 ≤ size I := by
  obtain ⟨h,hm,hp,hb,hl,hu,_⟩ := largest I a a b xs
  have count := nodup_bound _ _ simple (fun {x} _ => I.complete x)
  simp only [route,List.length_cons,List.length_append,List.length_nil] at count
  have small : xs.length + 1 ≤ size I := by unfold size; omega
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small) hp
  rw [I.diag, Rat.add_zero] at hl hu
  exact ⟨h,hm,hp,hb,hl,Rat.le_trans hu this,small⟩

end Orienteering.Grid
