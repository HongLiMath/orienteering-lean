import Orienteering.BandPivotCalls

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Calls
open Program
variable {fee : Charge V} {capF : Nat → Nat}

def fullWork (fee : Charge V) (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let M := Whole.disk I x (beta R)
  let J := focused I x M
  Param.visits (fun ds =>
    let B := mark x y x y ds
    seriesWork fee true J x B (Whole.zoneOf M B) ds (ticks I.vertices.length)) (demands I x y k)

def innerWork (fee : Charge V) (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  if pos : 0 < R then
    let t := beta R
    let nn := (beta_small pos).1
    Param.visits (fun e : V × V =>
      let J := common I (I.d a) x [e.1,e.2] t nn
      Param.visits (fun ds =>
        let B := mark x y e.1 e.2 ds
        seriesWork fee false J x B (channel I (I.d a) e.1 e.2 t B) ds (ticks I.vertices.length))
          (demands I e.1 e.2 k)) (pairsOf I.vertices I.vertices)
  else 0

def perList (capF : Nat → Nat) (k n : Nat) := Refine.listBound (n*n) k * rateBound capF n

theorem full_bound {k : Nat} (costs : Bounded fee k capF) (I : Instance V) (x y : V) (R : Rat) :
    fullWork fee I x y R k ≤ perList capF k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I x y k))
  exact fun ds mem => series_le costs true (focused I x (Whole.disk I x (beta R))) _
    (mark_start x y x y ds) (demand_width mem)

theorem inner_bound {k : Nat} (costs : Bounded fee k capF) (I : Instance V) (a : V) (R : Rat) (x y : V) :
    innerWork fee I a R x y k ≤ I.vertices.length*I.vertices.length * perList capF k I.vertices.length := by
  rw [innerWork]
  split
  next pos =>
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
    intro e _
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I e.1 e.2 k))
    intro ds mem
    let J := common I (I.d a) x [e.1,e.2] (beta R) (beta_small pos).1
    let B := mark x y e.1 e.2 ds
    have h := series_le costs false J (channel I (I.d a) e.1 e.2 (beta R) B)
      (mark_start x y e.1 e.2 ds) (demand_width mem)
    rw [show J.vertices = I.vertices from (common_profiles ..).1] at h
    exact h
  exact Nat.zero_le _

def byRadius (fee : Charge V) (I : Instance V) (a b : V) (k : Nat) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun y => fullWork fee J (Strip.loc a b i) y R k +
      innerWork fee J a R (Strip.loc a b i) y k) I.vertices) (Strip.states I)) (Strip.states I)

def radiusCap (capF : Nat → Nat) (k n : Nat) :=
  Strip.space n * (Strip.space n * (n * (perList capF k n + n*n * perList capF k n)))

theorem byRadius_bound {k : Nat} (costs : Bounded fee k capF) (I : Instance V) (a b : V) (R : Rat) :
    byRadius fee I a b k R ≤ radiusCap capF k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  intro y _
  let J := Cuts.muted I (Scales.regionMask I a i j)
  exact Nat.add_le_add (full_bound costs J (Strip.loc a b i) y R)
    (inner_bound costs J a R (Strip.loc a b i) y)

theorem radius_poly (pc : Poly capF) (k : Nat) : Poly (radiusCap capF k) := by
  have ph : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  have sheet : Poly (perList capF k) := (Refine.list_poly (input.times input) k).times (rate_poly pc)
  exact ph.times (ph.times (input.times (sheet.plus ((input.times input).times sheet))))


end Calls
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
