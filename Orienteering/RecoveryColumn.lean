import Orienteering.LeafScan
import Orienteering.GapExpand

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}

/-- One materialized Bellman column. The next column uses table
lookups, including in calls whose output walk is never selected. -/
abbrev Table (V : Type) := List (V × Pairs V)

def get (x : V) : Table V → Result (Pairs V)
  | [] => ⟨[],1⟩
  | (y,z)::rs => if x = y then ⟨z,3⟩ else
      let p := get x rs
      ⟨p.out,p.work+3⟩

theorem get_le (x : V) (t : Table V) : (get x t).work ≤ 3*t.length+1 := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    obtain ⟨y,w⟩ := e
    rw [get,List.length_cons]
    split <;> dsimp only <;> omega

theorem get_map (m : x ∈ xs) (p : V → Pairs V) :
    (get x (xs.map (fun z => (z,p z)))).out = p x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,get]
    split
    · next eq => subst y; rfl
    next ne => exact ih ((List.mem_cons.mp m).resolve_left ne)

def best (c : V × V → Rat) (j : Nat) (start : Pairs V) : List (Pairs V) → Result (Pairs V)
  | [] => ⟨start,1⟩
  | e::ls =>
    let t := best c j start ls
    ⟨better c e t.out,t.work+(e.length+t.out.length)*(j+6)+10⟩

omit [DecidableEq V] in
theorem best_out (c : V × V → Rat) (j : Nat) (start : Pairs V) (ls : List (Pairs V)) :
    (best c j start ls).out = choose c start ls := by
  induction ls with
  | nil => rfl
  | cons e ls ih => simp only [best,choose,ih]

omit [DecidableEq V] in
theorem best_le (hs : es.length ≤ n) (c : V × V → Rat) (j : Nat) (ls : List (Pairs V))
    (opts : ∀ e ∈ ls, e.length ≤ n) :
    (best c j es ls).work ≤ ls.length*((n+n)*(j+6)+10)+1 := by
  induction ls with
  | nil => simp [best]
  | cons e ls ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp opts
    have le : (best c j es ls).out.length ≤ n := by
      rw [best_out]
      rcases (choice (cost:=c) (es:=es) (ps:=ls)).1 with h|h
      · rw [h]; exact hs
      exact b _ h
    have m := Nat.mul_le_mul_right (j+6) (Nat.add_le_add a le)
    specialize ih b
    simp only [best,List.length_cons,Nat.succ_mul]
    omega

def row (I : Instance V) (c : V × V → Rat) (j : Nat) (t : Table V) (x : V) : Result (V × Pairs V) :=
  let a := get x t
  let b := walk (fun z =>
    let p := get z t
    ⟨(x,z)::p.out,p.work+3⟩) I.vertices
  let d := best c j a.out b.out
  ⟨(x,d.out),a.work+b.work+d.work+4⟩

def table (I : Instance V) (c : V × V → Rat) (j : Nat) (y : V) : Nat → Result (Table V)
  | 0 => walk (fun x => ⟨(x,direct x y),6⟩) I.vertices
  | k+1 =>
    let prev := table I c j y k
    let next := walk (row I c j prev.out) I.vertices
    ⟨next.out,prev.work+next.work+4⟩

theorem table_out (I : Instance V) (c : V × V → Rat) (j : Nat) (y : V) (k : Nat) :
    (table I c j y k).out = I.vertices.map fun v => (v,solveTo I c y k v) := by
  induction k with
  | zero => simp only [table,walk_out,solveTo]
  | succ k ih =>
    have le (v : V) := get_map (I.complete v) (solveTo I c y k)
    simp only [table,walk_out,row,best_out,ih,le]
    rw [solveTo,column_eq]
    rfl

theorem solve_eq (I : Instance V) (c : V × V → Rat) (j : Nat) (y : V) (k : Nat) (x : V) :
    (get x (table I c j y k).out).out = solveTo I c y k x := by
  rw [table_out]
  exact get_map (I.complete x) _

end Orienteering.Discount.Recovery
