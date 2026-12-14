import Orienteering.PortDirection

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

/-- A constraint on the step size t is t * rate ≤ room. -/
structure Limit where
  room : Rat
  rate : Rat

namespace Limit

variable {rs : List Limit} {r : Limit}

def cap (rs : List Limit) : Option Rat :=
  match rs with
  | [] => none
  | r :: tail =>
    match cap tail with
    | none => if 0 < r.rate then some (r.room/r.rate) else none
    | some t => if t*r.rate ≤ r.room then some t else some (r.room/r.rate)

def safe (rs : List Limit) (t : Rat) := ∀ r ∈ rs, t*r.rate ≤ r.room
def hit (rs : List Limit) (t : Rat) := ∃ r ∈ rs, 0 < r.rate ∧ t*r.rate = r.room

theorem missing (h : cap rs = none) : ∀ r ∈ rs, r.rate ≤ 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [cap] at h
    cases k : cap rs with
    | none =>
      simp only [k] at h
      rw [List.forall_mem_cons]
      exact ⟨by split at h <;> grind,ih k⟩
    | some t => simp only [k] at h; split at h <;> contradiction

theorem ratio (r : Limit) (pos : 0 < r.rate) (spare : 0 ≤ r.room) :
    0 ≤ r.room / r.rate ∧ (r.room / r.rate) * r.rate = r.room := by
  have eq := Rat.div_mul_cancel (a := r.room) (Rat.ne_of_gt pos)
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [eq]; grind) pos,eq⟩

theorem smaller (h : safe rs t) (ok : ∀ r ∈ rs, 0 ≤ r.room) (lo : 0 ≤ s) (hi : s ≤ t) :
    safe rs s := by
  intro r m
  by_cases p : 0 ≤ r.rate
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi p) (h _ m)
  have := Rat.mul_nonneg lo (show 0 ≤ -r.rate by grind)
  have := ok _ m
  grind

theorem bounded (ok : ∀ r ∈ rs, 0 ≤ r.room) (h : cap rs = some t) :
    0 ≤ t ∧ safe rs t ∧ hit rs t := by
  induction rs generalizing t with
  | nil => simp [cap] at h
  | cons r rs ih =>
    obtain ⟨spare,rest⟩ := List.forall_mem_cons.mp ok
    rw [cap] at h
    cases k : cap rs with
    | none =>
      simp only [k] at h
      split at h
      · next p =>
        cases h
        obtain ⟨lo,eq⟩ := ratio r p spare
        refine ⟨lo,?_,r,List.mem_cons_self,p,eq⟩
        intro a m
        rcases List.mem_cons.mp m with rfl | m
        · rw [eq]; exact Rat.le_refl
        have := Rat.mul_nonneg lo (show 0 ≤ -a.rate from by have := missing k a m; grind)
        have := rest _ m
        grind
      contradiction
    | some s =>
      obtain ⟨lo,yes,b,m,pos,eq⟩ := ih rest k
      simp only [k] at h
      split at h
      · next fit =>
        cases h
        exact ⟨lo,List.forall_mem_cons.mpr ⟨fit,yes⟩,b,List.mem_cons_of_mem _ m,pos,eq⟩
      next fail =>
        cases h
        have p : 0 < r.rate := by
          apply Rat.not_le.mp
          intro bad
          have := Rat.mul_nonneg lo (show 0 ≤ -r.rate by grind)
          grind
        obtain ⟨lo',hit'⟩ := ratio r p spare
        have le : r.room / r.rate ≤ s := Rat.le_of_mul_le_mul_right (by rw [hit']; grind) p
        exact ⟨lo',List.forall_mem_cons.mpr ⟨by rw [hit']; exact Rat.le_refl,smaller yes rest lo' le⟩,
          r,List.mem_cons_self,p,hit'⟩

def step (rs : List Limit) := (cap rs).getD 0

theorem spec (ok : ∀ r ∈ rs, 0 ≤ r.room) (fin : ∃ r ∈ rs, 0 < r.rate) :
    0 ≤ step rs ∧ safe rs (step rs) ∧ hit rs (step rs) := by
  unfold step
  cases k : cap rs with
  | none =>
    obtain ⟨r,m,p⟩ := fin
    exact False.elim ((Rat.not_le.mpr p) (missing k r m))
  | some t => exact bounded ok k

end Limit

end Orienteering.Discount
