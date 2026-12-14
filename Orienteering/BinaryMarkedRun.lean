import Orienteering.BinaryMarkedInput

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

def run (d e : Nat) (T : Tables V) (k n : Nat) (u v : V) (p : Fraction)
    (ok : Input d e T k n u v p) :=
  let a := Plain.run d e T k n u v p ok.plain
  let w := Fields.capacity d e n k
  let cfg := settingFor d e 0
  let b := runFixed T n w (cfg.ticks n) cfg.k cfg.idx cfg.n u v a.out.1.1 a.out.1.2.2 ok.marked
  (⟨Offers.mk a.out.1.2.1 b.out a.out.2,a.work+b.work+12⟩ : Eval _)

def runCost (d e n k : Nat) :=
  let cfg := settingFor d e 0
  Plain.runCost d e n k+fixedCost cfg n (Fields.capacity d e n k) (cfg.portCount n+2)+12

theorem run_spec (d e : Nat) (z : Data k T I B) (a : Holds k p R) (u v : V)
    (pos : 0 < R) (ok : Input d e T k I.vertices.length u v p) :
    let y := run d e T k I.vertices.length u v p ok
    y.out = offersFor I u v ((settingFor d e R).draft I u v R) ∧
      y.work ≤ runCost d e I.vertices.length k := by
  obtain ⟨f,o,l,t,c⟩ := Plain.run_spec d e z a u v ok.plain
  obtain ⟨r,w⟩ := run_fixed (Mixing.widen z (Fields.capacity_le d e _ _)) f
    (Landmarks.settings d e pos).wp u v l ok.marked
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add c w) _⟩
  have eq {x x' : List (Loops.Port V)} {y y' z z' : List (Loops.Proposal V)}
      (a : x = x') (b : y = y') (c : z = z') : Offers.mk x y z = Offers.mk x' y' z' := by
    rw [a,b,c]
  exact eq o r t

end Marked

end Orienteering.Binary
