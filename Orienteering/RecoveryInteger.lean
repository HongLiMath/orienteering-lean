import Orienteering.RecoveryIntegerRun

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

open Growth.Param
variable {tree : Wood V} {bs : List (Discount.Block V)}

def roundFlow (n j : Nat) (I : Instance V) (tree : Wood V) (A : V × V → Rat)
    (ends : E → V × V) (es : List E) (bs : List (Discount.Block V)) (c : Rat) :=
  let f := fun e => A (ends e)
  let z := process n j I ends f ⟨es,bs,[],fun _ => c⟩ (2*(bs.length + es.length)+1)
  let p := selected ends z.out.es z.out.w
  let t := expandBlocks j I tree p z.out.top
  Result.mk t.out (z.work+z.out.es.length*(readCost n+j+12)+t.work+8*n+14)

theorem round_eq (n j : Nat) (I : Instance V) (tree : Wood V) (A : V × V → Rat)
    (ends : E → V × V) (es : List E) (bs : List (Discount.Block V)) (c : Rat) :
    (roundFlow n j I tree A ends es bs c).out = integralize I tree A ends es bs (fun _ => c) := by
  simp only [roundFlow,process_eq,expand_eq,integralize]

def openCost (n j : Nat) := n*(scanCost (n+n*n) j + bridgeCost n)+1

theorem open_le (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ n)
    (s : Size n 0 z) (ends : E → V × V) (j : Nat) :
    (expandBlocks j I tree (selected ends z.es z.w) z.top).work ≤ openCost n j := by
  have tops : z.top.length ≤ n := s.remaining
  have len : (selected ends z.es z.w).length ≤ n := by
    rw [selected,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) s.keys
  exact Nat.le_trans (expand_le hi ht (Nat.add_le_add len (Nat.mul_le_mul_right n tops)) j)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ tops) 1)

def cost (n j : Nat) :=
  n*(stepCost n j+4)+1+n*(readCost n+j+12)+openCost n j+8*n+14

theorem round_le (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ n)
    (fuel : 2*(bs.length+es.length)+1 ≤ n) (j : Nat) (A : V × V → Rat)
    (ends : E → V × V) (c : Rat) :
    (roundFlow n j I tree A ends es bs c).work ≤ cost n j := by
  have start : Size n (2*(bs.length+es.length)+1)
      (⟨es,bs,[],fun _ => c⟩ : Discount.State V E) :=
    ⟨by dsimp; omega,by dsimp; omega,by simp [fuel],.inl ⟨_,rfl⟩⟩
  obtain ⟨s,p⟩ := process_le I ends (fun e => A (ends e)) start j
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_right _ fuel) 1))
    (Nat.mul_le_mul_right _ s.keys)) (open_le hi ht s ends j)) _) _

theorem cost_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => cost (f n) (g n)) := by
  have r := ((constant 6).times p).plus (constant 6)
  have t := (p.times ((step_poly p q).plus (constant 4))).plus (constant 1)
  have s := p.times ((r.plus q).plus (constant 12))
  have m := ((p.plus (p.times p)).times (((constant 2).times q).plus (constant 24))).plus
    (constant 20)
  have u := (p.times (m.plus (bridge_poly p))).plus (constant 1)
  exact (((t.plus s).plus u).plus ((constant 8).times p)).plus (constant 14)

end Orienteering.Discount.Recovery.Rounding
