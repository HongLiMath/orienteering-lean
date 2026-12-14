import Orienteering.BandMeterNext

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

variable [DecidableEq V] {b : Board V}

/-- Every column is recovered from a concrete list of rows. -/
theorem fill_state (I : Instance V) (rs ls : List V) (f : V → Result (Entry V)) :
    (fill I rs ls f).out.state =
      ⟨rs,ls,fun v => (f v).out.root,fun v => (f v).out.fixed,
        fun v => (f v).out.cash,fun v => (f v).out.age⟩ := by
  unfold Board.state
  simp only [fill_entry]
  rfl

def firstBoard (I : Instance V) (A : V → Bool) (lam : Rat) :=
  fill I I.vertices I.vertices (fun v => ⟨⟨v,A v,lam*I.w v,0⟩,6⟩)

theorem initial_eq (I : Instance V) (A : V → Bool) (lam : Rat) :
    (firstBoard I A lam).out.state = start I A lam := by
  rw [firstBoard,fill_state]
  simp only [start,column_eq]
  rfl

omit [DecidableEq V] in
theorem initial_work (I : Instance V) (A : V → Bool) (lam : Rat) :
    (firstBoard I A lam).work ≤ I.vertices.length*9+2 ∧
      (firstBoard I A lam).out.data.length = I.vertices.length := by
  exact (fill_bound I I.vertices I.vertices (fun v => ⟨⟨v,A v,lam*I.w v,0⟩,6⟩)
    (m:=6) (fun _ => Nat.le_refl _)).symm

def advanceRow (b : Board V) (t : Rat) (x : V) : Result (Entry V) :=
  let r := find x b.data
  let u := member x b.live
  let w := member r.out.root b.live
  let cash := if u.out ∧ r.out.fixed = false then r.out.cash - t else r.out.cash
  let age := r.out.age + (if w.out then t else 0)
  ⟨⟨r.out.root,r.out.fixed,cash,age⟩,r.work+u.work+w.work+9⟩

def advance (I : Instance V) (b : Board V) (t : Rat) :=
  fill I b.roots b.live (advanceRow b t)

theorem advance_eq (I : Instance V) (b : Board V) (t : Rat) :
    (advance I b t).out.state = b.state.advance I t := by
  rw [advance,fill_state]
  simp only [advanceRow,Board.state,State.advance,column_eq,State.increase,State.active,member_iff]

def advanceCost (n : Nat) := n*(15*n+16)+2

theorem advance_bound (h : bounded I.vertices.length b) (t : Rat) :
    bounded I.vertices.length (advance I b t).out ∧
      (advance I b t).work ≤ advanceCost I.vertices.length := by
  have each (x : V) : (advanceRow b t x).work ≤ 15*I.vertices.length+13 := by
    have := find_work x b.data
    have := member_work x b.live
    have := member_work (find x b.data).out.root b.live
    simp only [bounded] at h
    simp only [advanceRow]
    omega
  obtain ⟨len,cost⟩ := fill_bound I b.roots b.live (advanceRow b t) each
  exact ⟨⟨Nat.le_of_eq len,h.2⟩,cost⟩

end Orienteering.Growth.Meter
