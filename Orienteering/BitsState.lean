import Orienteering.BitsInput

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {s : State V} {o : Offer V} {p : Cursor V}

/-- This bound also applies off the open range, including ties and the
calls to the Boolean predicate at newly discovered breakpoints. -/
structure Fields (D b k : Nat) (s : State V) : Prop where
  age : ∀ x, Dyad D b k (s.age x)
  cash : ∀ x, Dyad D b k (s.cash x)

omit [DecidableEq V] in
theorem Fields.mono (a : Fields D b k s) (h : k ≤ j) : Fields D b j s :=
  ⟨fun x => (a.age x).mono h,fun x => (a.cash x).mono h⟩

omit [DecidableEq V] in
theorem Fields.term (a : Fields D b k s) (dist : ∀ x y, Scale D b (I.d x y))
    (time : Dyad D b k t) (i : Term V) :
    Dyad D b (k+3) (evalTerm I ⟨s,t⟩ i) := by
  have gap (x y : V) : Dyad D b (k+2) (s.gap I x y) :=
    (((Dyad.base (dist x y)).mono (Nat.zero_le k)).sub (a.age x)).sub (a.age y).next
  cases i with
  | zero => exact Dyad.zero ..
  | clock => exact time.mono (by omega)
  | cash x => exact (a.cash x).mono (by omega)
  | gap x y => exact (gap x y).next
  | halfGap x y => exact (gap x y).halve

theorem Fields.offer (a : Fields D b k s) (dist : ∀ x y, Scale D b (I.d x y))
    (mem : o ∈ offers I s) : Dyad D b (k+3) o.1 := by
  let c : Cursor V := ⟨s,0⟩
  have same : Same c.state c.state := ⟨rfl,rfl,rfl,rfl⟩
  have ord : StableOrder I c c := fun _ _ => Iff.rfl
  change o ∈ offers I c.state at mem
  rw [offers_repr same ord] at mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact a.term dist (Dyad.zero ..) u.1

theorem Fields.advance (a : Fields D b k s) (l : Dyad D b k t) :
    Fields D b (k+1) (s.advance I t) := by
  constructor
  · intro x
    rw [age_at,State.increase]
    apply (a.age x).add
    split
    · exact l
    · exact Dyad.zero ..
  · intro x
    rw [cash_at]
    split
    · exact (a.cash x).sub l
    · exact (a.cash x).next

theorem Fields.change (a : Fields D b k s) (e : Event V) :
    Fields D b (k+1) (Growth.change I s e) := by
  cases e with
  | deactivate x => exact ⟨fun i => (a.age i).next, fun i => (a.cash i).next⟩
  | join x y =>
    refine ⟨fun i => (a.age i).next,?_⟩
    intro i
    simp only [Growth.change,State.merge,column_eq]
    split
    · exact (a.cash _).add (a.cash _)
    · exact (a.cash _).next

theorem Fields.step (a : Fields D b k s) (l : Dyad D b (k+3) o.1) :
    Fields D b (k+5) (Growth.step I s o) :=
  ((a.mono (by omega)).advance l).change _

end Orienteering.Bits
