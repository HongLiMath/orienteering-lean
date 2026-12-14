import Orienteering.PrefixPool

/-! Bound the cost of constructing a strip, keeping the dependence on
the number of vertex masks explicit. The lists used for the count are
absent from the implementation. -/
namespace Orienteering.Prefix
open Grid Strip
variable {V : Type}

def parts : List V → List (List V)
  | [] => [[]]
  | x::xs =>
    let ys := parts xs
    ys ++ ys.map (x::·)

theorem parts_size (xs : List V) : (parts xs).length = 2^xs.length := by
  induction xs with
  | nil => simp [parts]
  | cons x xs ih =>
    simp only [parts,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem parts_mem {ys xs : List V} (h : ys.Sublist xs) : ys ∈ parts xs := by
  induction h with
  | slnil => exact .head _
  | cons _ _ ih => exact List.mem_append.mpr (.inl ih)
  | cons₂ _ _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

variable (I : Instance V)

def codes (a : V) (R : Rat) (h : V) :=
  (parts (bank I a R h)).flatMap fun vs =>
    (List.range (width (size I)+1)).map fun k => (vs,k)

def inventory (a : V) (R : Rat) : List (Key V) :=
  I.vertices.flatMap fun v =>
    I.vertices.flatMap fun h =>
      (codes I a R h).map fun z => (v,h,z)

def rowsBound (m w : Nat) := m * (m * (2^w * (width (m+1)+1))) + 1
def LocalSize (a : V) (R : Rat) (w : Nat) :=
  ∀ h, (bank I a R h).length ≤ w

theorem all_vertices (a : V) (R : Rat) : LocalSize I a R I.vertices.length :=
  fun _ => List.length_filter_le _ _

theorem inventory_size {a : V} {R : Rat} {w : Nat} (bound : LocalSize I a R w) :
    (inventory I a R).length ≤ rowsBound I.vertices.length w := by
  apply Nat.le_succ_of_le
  apply flat_bound
  intro v _
  apply flat_bound
  intro h _
  rw [List.length_map]
  have count : (parts (bank I a R h)).length ≤ 2^w := by
    rw [parts_size]
    exact Nat.pow_le_pow_right (by decide) (bound h)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
  apply flat_bound
  intro vs _
  simp [size]

variable [DecidableEq V]

theorem key_mem (a : V) (R : Rat) (q : Row V) : key I a R q ∈ inventory I a R := by
  have maskMem : mask I a R q.top q.visits ∈ parts (bank I a R q.top) :=
    parts_mem List.filter_sublist
  have item : (mask I a R q.top q.visits,index I R q) ∈ codes I a R q.top :=
    List.mem_flatMap.mpr ⟨_,maskMem,List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (index_bound I R q)),rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨_,I.complete q.last,List.mem_flatMap.mpr
    ⟨_,I.complete q.top,List.mem_map.mpr ⟨_,item,rfl⟩⟩⟩

theorem rows_le {a : V} {R : Rat} {w : Nat} (bound : LocalSize I a R w)
    (A : List V) (x : V) (k : Nat) :
    (table I a R A x k).length ≤ rowsBound I.vertices.length w := by
  cases k with
  | zero => exact Nat.succ_pos _
  | succ k =>
    exact Nat.le_trans (Frontier.width _ _ _ _ (fun q _ => key_mem I a R q)) (inventory_size I bound)

def expandedBound (m w : Nat) := rowsBound m w + rowsBound m w * m

theorem expansion_size {a : V} {R : Rat} {w : Nat} (bound : LocalSize I a R w)
    {A : List V} (small : A.length ≤ I.vertices.length) (x : V) (k : Nat) :
    (expand I a A (table I a R A x k)).length ≤ expandedBound I.vertices.length w := by
  have count := rows_le I bound A x k
  unfold expand
  rw [List.length_append]
  apply Nat.add_le_add count
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
  apply flat_bound
  intro q _
  rw [List.length_map]
  exact small

end Orienteering.Prefix
