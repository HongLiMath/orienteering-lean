import Orienteering.LeafTests
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

def peel (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) : Nat → Result (List V)
  | 0 => ⟨[],1⟩
  | k+1 =>
    let c := pickRun j I f bs ps xs p
    let flat := c.work + spanWork xs.length (j+3) + 8
    match c.out with
    | none => ⟨(xs.find? p).toList,flat⟩
    | some r =>
      let l := peel j I f bs ps xs r k
      let t := peel j I f bs ps (dropSet xs r) p k
      ⟨l.out ++ t.out, flat + 3*l.out.length + l.work + t.work⟩

theorem peel_out (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) (k : Nat) :
    (peel j I f bs ps xs p k).out = peelRun I f bs ps xs p k := by
  induction k generalizing xs p with
  | zero => rfl
  | succ k ih =>
    simp only [peel,peelRun,pick_eq]
    cases pick I f bs ps xs p <;> simp only [ih]

def peelNode (n j : Nat) := spanWork n (partWork n j)+2 + spanWork n (j+3)+8 + 3*n

theorem peel_cost (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n)
    (j : Nat) (p : V → Bool) (k : Nat) :
    (peel j I f bs ps xs p k).work ≤ calls I f bs ps xs p k * peelNode n j := by
  induction k generalizing xs p with
  | zero =>
    simp only [peel,calls,Nat.one_mul,peelNode]
    omega
  | succ k ih =>
    have est := pick_le sizes hx j p
    have sc : spanWork xs.length (j+3) ≤ spanWork n (j+3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _
    have bound := Nat.add_le_add_right (Nat.add_le_add est sc) 8
    simp only [peel,calls,pick_eq]
    cases eq : pick I f bs ps xs p with
    | none =>
      simp only [Nat.one_mul]
      exact Nat.le_trans bound (Nat.le_add_right ..)
    | some r =>
      have len := Nat.le_trans (work_mass I f bs ps xs r k).2 (Nat.le_trans (mass_le xs r) hx)
      have drop : (dropSet xs r).length ≤ n := Nat.le_trans (List.length_filter_le ..) hx
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
      simp only [peel_out]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound (Nat.mul_le_mul_left _ len))
        (ih hx r)) (ih drop p)

def peelLimit (n j : Nat) := (2*n+1)*peelNode n j

theorem peel_le (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n)
    (j : Nat) (p : V → Bool) (k : Nat) :
    (peel j I f bs ps xs p k).work ≤ peelLimit n j := by
  refine Nat.le_trans (peel_cost sizes hx j p k) (Nat.mul_le_mul_right _ ?_)
  have := mass_le xs p
  have := (work_mass I f bs ps xs p k).1
  omega

end Orienteering.Growth.Param.Wood.Measure
