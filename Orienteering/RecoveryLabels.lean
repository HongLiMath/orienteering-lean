import Orienteering.RecoveryColumn

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}

def rowCost (n j : Nat) :=
  (3*n+1) + (n*(3*n+1+3+2)+1) + (n*((n+1+(n+1))*(j+6)+10)+1) + 4

theorem row_le (c : V × V → Rat) (j : Nat) (x y : V) (hi : I.vertices.length ≤ n) (hk : k < n) :
    (row I c j (table I c j y k).out x).work ≤ rowCost n j := by
  let t := (table I c j y k).out
  let b := walk (fun z : V => let r := get z t
                              ⟨(x,z)::r.out,r.work+3⟩) I.vertices
  have len : t.length ≤ n := by unfold t; rw [table_out,List.length_map]; exact hi
  have read (v : V) : (get v t).work ≤ 3*n+1 :=
    Nat.le_trans (get_le v _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)
  have bw : b.work ≤ n*(3*n+1+3+2)+1 :=
    Nat.le_trans (walk_work _ _ (m:=3*n+1+3) (fun v _ => Nat.add_le_add_right (read v) _))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  have bl : b.out.length ≤ n := by unfold b; rw [walk_out,List.length_map]; exact hi
  have size (z : V) : (get z t).out.length ≤ n := by
    unfold t
    rw [solve_eq]
    exact Nat.le_trans (solve_spec ..).2 hk
  have paths : ∀ e ∈ b.out, e.length ≤ n+1 := by
    unfold b
    rw [walk_out]
    intro e m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact Nat.succ_le_succ (size v)
  have choose := best_le (Nat.le_succ_of_le (size x)) c j _ paths
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (read x) bw)
    (Nat.le_trans choose (Nat.add_le_add_right (Nat.mul_le_mul_right _ bl) _))) _

def colCost (n j : Nat) := n*(rowCost n j+2)+1+4

theorem table_le (c : V × V → Rat) (j : Nat) (y : V) (hi : I.vertices.length ≤ n)
    (hk : k ≤ n) : (table I c j y k).work ≤ n*(6+2)+1+k*colCost n j := by
  induction k with
  | zero =>
    rw [table,Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans (walk_work _ _ (m:=6) (fun _ _ => Nat.le_refl _))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  | succ k ih =>
    have w := walk_work (row I c j (table I c j y k).out) I.vertices
      (fun v _ => row_le c j v y hi hk)
    have u := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
    specialize ih (Nat.le_of_succ_le hk)
    simp only [table,Nat.succ_mul,colCost] at ih ⊢
    omega

def solve (I : Instance V) (c : V × V → Rat) (j : Nat) (y : V) (k : Nat) (x : V) :
    Result (Pairs V) :=
  let t := table I c j y k
  let a := get x t.out
  ⟨a.out,t.work+a.work+3⟩

def solveCost (n j : Nat) := n*(6+2)+1+n*colCost n j+(3*n+1)+3

theorem solve_le (c : V × V → Rat) (j : Nat) (x y : V) (hi : I.vertices.length ≤ n)
    (hk : k ≤ n) : (solve I c j y k x).work ≤ solveCost n j := by
  have le := get_le x (table I c j y k).out
  have size : (table I c j y k).out.length ≤ n := by rw [table_out,List.length_map]; exact hi
  have price := table_le c j y hi hk
  have prod := Nat.mul_le_mul_right (colCost n j) hk
  simp only [solve,solveCost]
  omega

theorem solve_poly {a b : Nat → Nat} (p : Poly a) (q : Poly b) :
    Poly (fun n => solveCost (a n) (b n)) := by
  have r := ((constant 3).times p).plus (constant 1)
  have scan := (p.times ((r.plus (constant 3)).plus (constant 2))).plus (constant 1)
  have x := p.plus (constant 1)
  have ch := (p.times (((x.plus x).times (q.plus (constant 6))).plus (constant 10))).plus (constant 1)
  have per := ((r.plus scan).plus ch).plus (constant 4)
  have c := ((p.times (per.plus (constant 2))).plus (constant 1)).plus (constant 4)
  exact ((((p.times (constant (6+2))).plus (constant 1)).plus (p.times c)).plus r).plus (constant 3)

end Orienteering.Discount.Recovery
