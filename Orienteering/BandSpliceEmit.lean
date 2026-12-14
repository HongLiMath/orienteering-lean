import Orienteering.BandSpliceMeter
import Orienteering.RecoveryReal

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

variable {p : Pairs V × Pairs V}

open Wood.Measure

theorem view_sizes (xs vs : List V) (d : List V × V) (md : d ∈ Wood.views xs vs) :
    d.1.length ≤ xs.length := by
  induction vs generalizing xs with
  | nil => contradiction
  | cons v vs ih =>
    rw [Wood.views,List.mem_cons] at md
    rcases md with rfl|m
    · exact Nat.le_refl _
    exact Nat.le_trans (ih _ m) (List.length_filter_le ..)

theorem dimensions (J : Instance V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) (x y : V) :
    (run J B l p).out.length ≤ J.vertices.length ∧
    ∀ d ∈ (run J B l p).out, d.1.length ≤ J.vertices.length := by
  let g := Growth.run J B l
  let f := finish J p.1 g.periods
  let vs := promoted J p.1 p.2 g.periods
  let bs := blockList J g.periods g.last
  let ps := rules p.1 g.periods
  have len : vs.length ≤ J.vertices.length := sweep_size f (rules p.2 g.periods) _ _
  rw [run_eq J x y]
  change (Wood.views vs (Wood.plan J f bs ps vs)).length ≤ _ ∧
    ∀ d ∈ Wood.views vs (Wood.plan J f bs ps vs), d.1.length ≤ _
  rw [Wood.views_size]
  exact ⟨Nat.le_trans (removal_size J f bs ps _ _) len,
    fun d m => Nat.le_trans (view_sizes _ _ _ m) len⟩

/-- The actual middle lists are returned, so their order, lengths and
rewards are those of the original step function. -/
def emit (J : Instance V) (x y : V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) :
    Growth.Meter.Result (List (List V)) :=
  let g := Growth.Meter.evaluate J B l
  let t := run J B l p
  let z := Growth.Meter.walk (fun d => Recovery.recover J x y p.1 g.out.periods d.1) t.out
  ⟨z.out,t.work + g.work + z.work + 4⟩

theorem emit_eq (J : Instance V) (x y : V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) :
    (emit J x y B l p).out = step J x y B l p.1 p.2 := by
  simp only [emit,Growth.Meter.walk_out,Growth.Meter.evaluate_eq,Recovery.recover_eq]
  rw [run_eq J x y]
  rfl

def emitCost (b n : Nat) :=
  cost b n + Growth.Meter.limit n + (n*(Recovery.recoverCost (room b n)+2)+1)+4

theorem emit_le (lp : 0 ≤ l) (J : Instance V) (x y : V) (A : V → Bool)
    {b : Nat} (len : inspect p ≤ editBound b J.vertices.length) :
    (emit J x y A l p).work ≤ emitCost b J.vertices.length := by
  have growth := Growth.length_bound J A lp
  have ⟨num,size⟩ := dimensions J A l p x y
  have hi : J.vertices.length ≤ room b J.vertices.length := by unfold room; omega
  have he : p.1.length+(Growth.run J A l).periods.length ≤ room b J.vertices.length := by
    unfold inspect at len
    unfold room
    omega
  simp only [emit,Growth.Meter.evaluate_eq]
  refine Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (run_le lp J A len) (Growth.Meter.evaluate_bound J A lp)) ?_) _
  refine Nat.le_trans (Growth.Meter.walk_work _ _ ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ num) _)
  exact fun d m => Recovery.recover_le hi he (Nat.le_trans (size d m) hi) x y

theorem emit_poly {f : Nat → Nat} (b : Poly f) : Poly (fun n => emitCost (f n) n) := by
  have n := Poly.input
  have tri := (constant 3).times n
  have w := (b.plus n).plus (constant 2)
  have e := ((constant 1).plus w).plus w
  have r : Poly (fun n => room (f n) n) :=
    ((n.plus tri).plus (e.plus tri)).plus ((tri.plus (constant 1)).times n)
  exact (((cost_poly b).plus Growth.Meter.limit_poly).plus
    ((n.times ((Recovery.recover_poly r).plus (constant 2))).plus (constant 1))).plus (constant 4)

end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
