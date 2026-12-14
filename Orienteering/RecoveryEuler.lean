import Orienteering.RecoveryLabels
import Orienteering.EulerWalk

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}

/-- Charge search, erasure and concatenation on the actual recursive
subproblems. A failed trial can also leave unused edges. -/
def trace (x : V) (es : Pairs V) : Nat → Result (Euler.Result V)
  | 0 => ⟨⟨[],es,1⟩,2⟩
  | k+1 =>
    match es.find? (Euler.incident x) with
    | none => ⟨⟨[],es,1⟩,8*es.length+8⟩
    | some e =>
      let z := Euler.other x e
      let r := trace z (es.erase e) k
      let s := trace x r.out.rest k
      ⟨Euler.join x z r.out s.out,
        18*es.length + 4*s.out.visits.length + 24 + r.work + s.work⟩

theorem trace_eq (x : V) (es : Pairs V) (k : Nat) :
    (trace x es k).out = Euler.follow x es k := by
  induction k generalizing x es with
  | zero => rfl
  | succ k ih =>
    rw [trace,Euler.follow]
    cases es.find? (Euler.incident x) <;> simp only [ih]

def node (n : Nat) := 26*n+24

theorem trace_le (x : V) (k : Nat) (he : es.length ≤ n) :
    (trace x es k).work ≤ (Euler.follow x es k).calls * node n := by
  induction k generalizing x es with
  | zero => simp only [trace,Euler.follow,Nat.one_mul,node]; omega
  | succ k ih =>
    rw [trace,Euler.follow]
    cases eq : es.find? (Euler.incident x) with
    | none => simp only [Nat.one_mul,node]; omega
    | some e =>
      let z := Euler.other x e
      let r := Euler.follow z (es.erase e) k
      let s := Euler.follow x r.rest k
      have er : (es.erase e).length ≤ n := Nat.le_trans (List.length_erase_le ..) he
      have first := ih z er
      have tail : r.rest.length ≤ n := by
        have work := (Euler.work_bound z (es.erase e) k).1
        change r.calls + 2*r.rest.length = _ at work
        omega
      have second := ih x tail
      have size : s.visits.length ≤ 2*n := by
        have le := (Euler.work_bound x r.rest k).2
        change s.visits.length + 2*s.rest.length = _ at le
        omega
      have loc : 18*es.length + 4*s.visits.length + 24 ≤ node n := by unfold node; omega
      simp only [trace_eq,Euler.join,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add loc first) second

def clean (x y : V) : List V → Result (List V)
  | [] => ⟨[],1⟩
  | v::xs =>
    let p := member v xs
    let tail := clean x y xs
    ⟨if v=x ∨ v=y ∨ p.out then tail.out else v::tail.out,tail.work+p.work+8⟩

theorem clean_eq (x y : V) (xs : List V) : (clean x y xs).out = tidy x y xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [clean,tidy,member_iff,ih]

theorem clean_le (x y : V) (hx : xs.length ≤ n) :
    (clean x y xs).work ≤ xs.length*(2*n+9)+1 := by
  induction xs with
  | nil => simp [clean]
  | cons v xs ih =>
    have h := member_work v xs
    rw [List.length_cons] at hx
    specialize ih (by omega)
    simp only [clean,List.length_cons]
    rw [Nat.succ_mul]
    omega

def tour (x y : V) (es : Pairs V) : Result (List V) :=
  let p := trace x es es.length
  let a := clean x y p.out.visits
  ⟨a.out,es.length+p.work+a.work+5⟩

def tourCost (n : Nat) := n+(2*n+1)*node n+(2*n*(2*(2*n)+9)+1)+5

theorem tour_eq (x y : V) (es : Pairs V) : (tour x y es).out = Euler.walk x y es := by
  simp only [tour,clean_eq,trace_eq,Euler.walk]

theorem tour_le (x y : V) (h : es.length ≤ n) : (tour x y es).work ≤ tourCost n := by
  have bound := Euler.work_bound x es es.length
  dsimp only at bound
  have cc : (Euler.follow x es es.length).calls ≤ 2*n+1 := by omega
  have sz : (Euler.follow x es es.length).visits.length ≤ 2*n := by omega
  simp only [tour,trace_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
    (Nat.le_trans (trace_le _ _ h) (Nat.mul_le_mul_right _ cc)))
    (Nat.le_trans (clean_le x y sz) (Nat.add_le_add_right (Nat.mul_le_mul_right _ sz) _))) _

theorem tour_poly {a : Nat → Nat} (p : Poly a) : Poly (fun n => tourCost (a n)) := by
  have c := ((constant 26).times p).plus (constant 24)
  have e := (constant 2).times p
  have v := (e.times (((constant 2).times e).plus (constant 9))).plus (constant 1)
  exact ((p.plus ((e.plus (constant 1)).times c)).plus v).plus (constant 5)

end Orienteering.Discount.Recovery
