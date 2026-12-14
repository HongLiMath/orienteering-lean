import Orienteering.BinaryMarkedRun

namespace Orienteering.Binary

namespace Marked
open Bits Growth Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Growth.Completion.Virtual
open Growth.Meter (Result)
open Evaluation (charged joinRows)
open Mixing (Sim PairReady)
open Flow (Charge)
open Forest (Journal)

variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {u v orig : V} {left right : List (Charge V)} {f f' : Landmark.Proposal V}
    {d : Landmarks.Task V} {plan : Completion.Plan V} {cfg : Landmarks.Config}
    {g : Landmarks.Guess V} {π : Fraction × Fraction} {θ : Rat × Rat}
    {α β : Journal V} {r s : Growth.Record V}
variable {a₀ : Fields.Numbers} {lab : DP.Labels V} {ports : List (Loops.Port V)}

open Landmarks (settingFor)
open Poly
theorem fixed_poly (cfg : Landmarks.Config) {n k b : Nat → Nat} (pn : Poly n)
    (pk : Poly k) (pb : Poly b) : Poly fun i => fixedCost cfg (n i) (k i) (b i) :=
  let r := composed cfg.walk_poly pn
  let a := Fields.adjustCost_poly pk (Fields.availableCost_poly pk)
  let u := ((a.plus (execute_poly cfg pn pk)).plus ((constant 12).times (r.plus
    (constant 1)))).plus ((constant 64).times ((pb.plus pk).plus (constant 1)))
  let v := many_poly pn u r
  (many_poly pb (many_poly pb v (pn.times r)) (pb.times (pn.times r))).plus
    ((constant 32).times (pb.plus (constant 1)))

theorem run_poly (d e : Nat) : Bivariate (runCost d e) := by
  intro n k pn pk
  let cfg := settingFor d e 0
  let w := Fields.capacity_poly d e pn pk
  let f := fixed_poly cfg pn w ((composed cfg.port_poly pn).plus (constant 2))
  exact ((Plain.run_poly d e pn pk).plus f).plus (constant 12)

theorem from_radius (d e : Nat) :
    ∃ C D : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (T : Tables V)
      (k : Nat) (B R : Rat) (p : Fraction) (u v : V)
      (z : Data k T I B) (a : Holds k p R) (_ : 0 < R),
      let y := run d e T k I.vertices.length u v p (input_spec d e z a u v)
      y.out = offersFor I u v ((settingFor d e R).draft I u v R) ∧
        y.work ≤ C*(I.vertices.length+k+1)^D := by
  obtain ⟨C,D,t⟩ := Bivariate.uniform (run_poly d e)
  refine ⟨C,D,?_⟩
  intro V inst I T k B R p u v z a pos
  obtain ⟨e,c⟩ := run_spec d e z a u v pos (input_spec d e z a u v)
  exact ⟨e,Nat.le_trans c (t _ _)⟩

end Marked

end Orienteering.Binary
