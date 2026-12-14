import Orienteering.BitsCursor

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

/-- The original numbers need not share a denominator. -/
structure Raw (b : Nat) (I : Instance V) : Prop where
  dist : ∀ x y, Size b (I.d x y)
  prize : ∀ x, Size b (I.w x)

theorem common (xs : List Rat) (h : ∀ x ∈ xs, Size b x) :
    ∃ D : Nat, 0 < D ∧ D ≤ 2^(xs.length*b) ∧ ∀ x ∈ xs, Scale D (xs.length*b) x := by
  induction xs with
  | nil => exact ⟨1,by decide,one_le_pow _,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨D,p,d,s⟩ := ih t
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨D*x.den,Nat.mul_pos p (Nat.pos_of_ne_zero x.den_nz),prod_pow d a.2,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl | e
    · rw [Nat.mul_comm D,Nat.add_comm]
      exact a.scale.extend d
    · exact (s y e).extend a.2

def inputBits (n b : Nat) := (n*n+n+1)*b

omit [DecidableEq V] in
theorem Raw.data (a : Raw b I) (h : Size b t) :
    ∃ D, Data D (inputBits I.vertices.length b) I t := by
  let xs := I.vertices.flatMap fun x => I.vertices.map (I.d x)
  let ys := I.vertices.map I.w
  have len (l : List V) : (l.flatMap fun x => I.vertices.map (I.d x)).length =
      l.length * I.vertices.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  have bits : inputBits I.vertices.length b = (t :: (xs ++ ys)).length*b := by
    simp only [inputBits,List.length_cons,List.length_append,xs,ys,List.length_map,len]
  rw [bits]
  have small : ∀ x ∈ (t :: (xs ++ ys)), Size b x := by
    intro z m
    rcases List.mem_cons.mp m with rfl | e
    · exact h
    rcases List.mem_append.mp e with i|i
    · obtain ⟨x,_,e⟩ := List.mem_flatMap.mp i
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp e
      exact a.dist x y
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
      exact a.prize x
  obtain ⟨D,p,d,s⟩ := common _ small
  refine ⟨D,p,d,?_,?_,s t (by simp)⟩
  · exact fun x y => s _ (List.mem_cons_of_mem t (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩)))
  · exact fun x => s _ (List.mem_cons_of_mem t (List.mem_append_right _
      (List.mem_map.mpr ⟨x,I.complete x,rfl⟩)))

omit [DecidableEq V] in
theorem Raw.mono (a : Raw b I) (le : b ≤ j) : Raw j I :=
  ⟨fun x y => (a.dist x y).mono le, fun x => (a.prize x).mono le⟩

end Orienteering.Bits
