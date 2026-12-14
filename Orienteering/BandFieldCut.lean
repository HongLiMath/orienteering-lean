import Orienteering.BandFieldGuess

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
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}
namespace Large
open Growth.Completion.Restricted.Series.Landmarks
open Accuracy (extent stepSize times)

def cuts (c : Config) (I : Instance V) (a : V) (R : Rat) : Meter.Result (List (Loops.Port V)) :=
  let gs := guesses I c.k
  let n := I.vertices.length
  let ps := I.vertices.flatMap fun x => I.vertices.flatMap fun y =>
    gs.flatMap fun g => (perGuess c I a x y R g).out
  let cost := Param.visits (fun x => Param.visits (fun y => Param.visits
    (fun g => (perGuess c I a x y R g).work) gs) I.vertices) I.vertices
  ⟨ps,cost+12*ps.length+(n+1)*(n+1)*(8*gs.length+8)⟩

def cutCost (c : Config) (n : Nat) :=
  n*(n*(guessCount n c.k * pairCost n (c.ticks n))) + 12*c.newPorts n+
    (n+1)*(n+1)*(8*guessCount n c.k+8)

theorem cut_poly (c : Config) : Poly (cutCost c) := by
  have g := Config.guess_poly c.k
  exact ((input.times (input.times (g.times (cost_poly c)))).plus
    ((constant 12).times c.new_poly)).plus ((Poly.succ.times Poly.succ).times
      (((constant 8).times g).plus (constant 8)))

theorem cuts_eq (c : Config) (I : Instance V) (a : V) (R : Rat) :
    (cuts c I a R).out = c.cutStates I a R := by
  simp only [cuts,perGuess_eq,Config.cutStates]

theorem cuts_le (c : Config) (I : Instance V) (a : V) (R : Rat) :
    (cuts c I a R).work ≤ cutCost c I.vertices.length := by
  have size := c.new_count I a R
  rw [← cuts_eq] at size
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_left 12 size))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (guesses_bound I c.k)) _))
  apply Param.visits_bound
  intro x _
  apply Param.visits_bound
  intro y _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (guesses_bound I c.k))
  exact fun g _ => perGuess_le c I a x y R g

end Large
end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
