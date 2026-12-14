import Orienteering.PackedOuter

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

open Program Poly

def capacity (n : Nat) := graphCount n*(columns (n+1)+1)

def perPair (n m : Nat) :=
  1+graphCount n*perGraph n (n+1) m

def perPivot (n m : Nat) :=
  perPair n m + perPair n m + (capacity n + capacity n)*(n+8)+10

theorem pivot_work (I : Instance V) (D : Builder V) (s t : V)
    (h : Counts I D m) (vs : List V) (mem : vs ⊆ pivots I s t) :
    (fromPivots (family I D (Grid.size I)) s t I.vertices.length vs).work ≤
      1 + vs.length*perPivot I.vertices.length m := by
  let G := family I D (Grid.size I)
  have sz : SizeBound (walks G) (capacity I.vertices.length) I.vertices.length :=
    list_bound I G (sizes I D _ (Nat.le_refl _))
  induction vs with
  | nil => simp [fromPivots]
  | cons v vs ih =>
    obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp (mem (.head _))).2
    have left : (preprocessed s v (G s v)).work ≤ perPair I.vertices.length m :=
      many I D (Nat.le_refl _) h l.symm
    have right : (preprocessed v t (G v t)).work ≤ perPair I.vertices.length m :=
      many I D (Nat.le_refl _) h r
    have sizes : (preprocessed s v (G s v)).out.length + (preprocessed v t (G v t)).out.length ≤
        capacity I.vertices.length + capacity I.vertices.length := by
      rw [answers,answers]
      exact Nat.add_le_add (sz s v l.symm).1 (sz v t r).1
    have le := Nat.mul_le_mul_right (I.vertices.length+8) sizes
    specialize ih (fun {_} m => mem (.tail _ m))
    rw [fromPivots,List.length_cons,Nat.succ_mul]
    unfold perPivot at ih ⊢
    dsimp only [G] at left right le ⊢
    omega

def total (n m : Nat) := 1+n*perPivot n m +
  (n*(capacity n + capacity n)*scanCharge n (n+1)+1) + 5*n+4

theorem total_le (I : Instance V) (D : Builder V) (s t : V) (B : Rat)
    (h : Counts I D m) :
    (evaluateFamily I (family I D (Grid.size I)) s t B).work ≤ total I.vertices.length m := by
  have piv := Nat.le_trans (pivot_work I D s t h (pivots I s t) (fun {_} h => h))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (pivots_le I s t)) _)
  have scan := (outer_bounds I _ (sizes I D (Grid.size I) (Nat.le_refl _)) s t B).2.2.2
  simp only [evaluateFamily,pivot_out,(winner_eq ..).2]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add piv
    (Nat.add_le_add_right scan _)) _) _

theorem total_poly {f : Nat → Nat} (h : Poly f) : Poly (fun n => total n (f n)) := by
  have c := graphs.times cols
  have pair := (constant 1).plus (graphs.times (per_poly h))
  have pivot := ((pair.plus pair).plus ((c.plus c).times (input.plus (constant 8)))).plus (constant 10)
  have first := ((constant 2).times input).times (succ.plus (constant 3))
  have rest := (constant 2).times (succ.plus (constant 1))
  have scan := (input.times (c.plus c)).times ((first.plus rest).plus (constant 2))
  exact ((((constant 1).plus (input.times pivot)).plus (scan.plus (constant 1))).plus
    ((constant 5).times input)).plus (constant 4)

end Orienteering.DP.Packed
