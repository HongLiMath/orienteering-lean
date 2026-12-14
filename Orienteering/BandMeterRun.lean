import Orienteering.BandMeterChange

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

open Poly
variable [DecidableEq V] {b : Board V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}

def act (I : Instance V) (b : Board V) (o : Offer V) : Result (Board V) :=
  let p := advance I b o.1
  let q := modify I p.out o.2
  ⟨q.out,p.work+q.work+2⟩

theorem act_eq (I : Instance V) (b : Board V) (o : Offer V) :
    (act I b o).out.state = step I b.state o := by
  simp only [act,modify_eq,advance_eq,step]

def loop (I : Instance V) (b : Board V) : Nat → Result (Record V)
  | 0 => ⟨⟨[],b.state⟩,4⟩
  | k+1 =>
    let p := choose I b
    match p.out with
    | none => ⟨⟨[],b.state⟩,p.work+5⟩
    | some o =>
      let q := act I b o
      let r := loop I q.out k
      ⟨⟨⟨b.state,o⟩::r.out.periods,r.out.last⟩,p.work+q.work+r.work+8⟩

theorem loop_eq (I : Instance V) (b : Board V) (k : Nat) :
    (loop I b k).out = simulate I b.state k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [loop,simulate]
    dsimp only
    rw [choose_eq]
    cases next I b.state with
    | none => rfl
    | some o => simp only [ih,act_eq]

def pass (n : Nat) := selection n + (advanceCost n + modifyCost n + 2) + 8

theorem loop_bound (h : History I A lam fs b.state) (size : b.data.length ≤ I.vertices.length)
    (k : Nat) : (loop I b k).work ≤ k*pass I.vertices.length+4 := by
  induction k generalizing b fs with
  | zero => simp [loop]
  | succ k ih =>
    have rank := h.rank
    simp only [State.rank,Board.state] at rank
    have ok : bounded I.vertices.length b := ⟨size,by omega,by omega⟩
    have pick := choose_bound ok
    rw [loop,Nat.add_mul,Nat.one_mul]
    dsimp only
    split
    · simp only [pass]
      omega
    next o ev =>
      have done : next I b.state = some o := (choose_eq I b).symm.trans ev
      have past : History I A lam (fs ++ [⟨b.state,o⟩]) (act I b o).out.state := by
        rw [act_eq]
        exact h.event done
      obtain ⟨fit,u⟩ := advance_bound ok o.1
      obtain ⟨num,v⟩ := modify_bound fit o.2
      have budget : (act I b o).work ≤ advanceCost I.vertices.length + modifyCost I.vertices.length + 2 :=
        Nat.add_le_add_right (Nat.add_le_add u v) 2
      have rest := ih past num
      simp only [pass] at rest ⊢
      omega

def evaluate (I : Instance V) (A : V → Bool) (lam : Rat) : Result (Record V) :=
  let p := firstBoard I A lam
  let r := loop I p.out (3*I.vertices.length)
  ⟨r.out,p.work+r.work+I.vertices.length+3⟩

def limit (n : Nat) := n*9+2+(3*n*pass n+4)+n+3

/-- All frames, including those at ties and the final state, are equal. -/
theorem evaluate_eq (I : Instance V) (A : V → Bool) (lam : Rat) :
    (evaluate I A lam).out = run I A lam := by
  simp only [evaluate,loop_eq,initial_eq,run]

theorem evaluate_bound (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    (evaluate I A lam).work ≤ limit I.vertices.length := by
  have first : History I A lam [] (firstBoard I A lam).out.state := by
    rw [initial_eq]
    exact .beginRun pos
  obtain ⟨init,size⟩ := initial_work I A lam
  have steps := loop_bound first (Nat.le_of_eq size) (3*I.vertices.length)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add init steps) _) _

theorem limit_poly : Poly limit := by
  have c : Poly checkCost := ((constant 18).times input).plus (constant 22)
  have r : Poly rowBound := (input.times (c.plus (constant 5))).plus (constant 1)
  have s : Poly selection := (((constant 3).times input).plus (constant 3)).plus
    ((input.times (r.plus (constant 2))).plus r)
  have a : Poly advanceCost :=
    (input.times (((constant 15).times input).plus (constant 16))).plus (constant 2)
  have u : Poly modifyCost :=
    ((input.times (((constant 9).times input).plus (constant 21))).plus
      ((constant 42).times input)).plus (constant 12)
  have p : Poly pass := (s.plus ((a.plus u).plus (constant 2))).plus (constant 8)
  exact ((((input.times (constant 9)).plus (constant 2)).plus
    ((((constant 3).times input).times p).plus (constant 4))).plus input).plus (constant 3)

theorem polynomial :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V)
      (A : V → Bool) (l : Rat), 0 ≤ l →
      (evaluate I A l).out = run I A l ∧ (evaluate I A l).work ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := limit_poly
  exact ⟨C,d,fun _ _ I A l p =>
    ⟨evaluate_eq I A l,Nat.le_trans (evaluate_bound I A p) (h _)⟩⟩

end Orienteering.Growth.Meter
