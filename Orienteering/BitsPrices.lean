import Orienteering.BitsInput
import Orienteering.ParamGrid

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {n m : Nat} {η limit high : Rat} {jobs : List Job}

theorem Size.one (b : Nat) : Size b 1 := ⟨one_le_pow _,one_le_pow _⟩

theorem idx (i : Nat) : i < 2^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem Size.index {i n : Nat} (h : i ≤ n) : Size n (i : Rat) :=
  Size.nat (Nat.le_trans h (Nat.le_of_lt (idx _)))

omit [DecidableEq V] in
theorem Size.peak {f : V → Rat} (h : ∀ x, Size b (f x)) (xs : List V) :
    Size b (Growth.peak f xs) := by
  induction xs with
  | nil => exact Size.zero _
  | cons x xs ih =>
    rw [Growth.peak]
    split
    · exact ih
    · exact h x

omit [DecidableEq V] in
theorem Raw.upper (a : Raw b I) (l : Size b limit) :
    Size (2*b+1) (Growth.upper I limit) := by
  apply Size.peak
  intro x
  split
  · exact ((l.add (Size.one 0)).div (a.prize x)).mono (by omega)
  · exact Size.zero _

theorem top_bound (l : Size b limit) (a : ∀ r ∈ jobs, Raw b r.data) :
    Size (2*b+1) (top limit jobs) := by
  induction jobs with
  | nil => exact Size.zero _
  | cons r rs ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp a
    simp only [top]
    split
    · exact ih q
    · exact p.upper l

theorem moment_bound (d : Size b η) (le : m ≤ n) (mem : t ∈ moments η m) :
    Size (n+b) t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hi
  exact (Size.index (show i ≤ n by omega)).mul d

omit [DecidableEq V] in
theorem Raw.breaks (a : Raw b I) (d : Size b η) (le : m ≤ n) (mem : t ∈ Growth.breaks I η m) :
    Size (n+b+b) t := by
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp mem
  split at mem
  · obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
    exact (moment_bound d le (List.mem_map.mpr ⟨i,h,rfl⟩)).div (a.prize x)
  · contradiction

end Orienteering.Bits
