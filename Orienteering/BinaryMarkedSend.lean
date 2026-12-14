import Orienteering.BinaryMarkedJobs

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
open Param
variable {zs : List (Fraction × Fraction)} {js : List Forest.InputJob} {ps : List Param.Job}
variable {z₀ : Packet V} {us : List (Packet V)} {gs : List (Landmarks.Guess V)}
variable {cs : List (Checked k V)} {z₁ : Checked k V}

def lower (k : Nat) (z : Packet V) (e : DP.Arc V) :=
  (⟨e.emit.tail.filterMap z.restore,(Fields.screenTestCost k+12)*(e.emit.length+1)⟩ : Eval _)

def send (n k m i N t : Nat) (u v : V) (p a q : Fraction)
    (zs : List (Fraction × Fraction)) (z : Checked k V) :=
  let h := Landmark.allBound N t n
  let j := Evaluation.vetCost (2*t+3)
  let y := rows z.packet.table k h j m i N t z.ok u v z.packet.guess p a q zs
  let x := visit (lower k z.packet) y.out
  (⟨x.out,y.work+x.work+10⟩ : Eval _)

def bound (n k m N t : Nat) :=
  rowCount n k (Landmark.allBound N t n) (Evaluation.vetCost (2*t+3)) m N t

def sendCost (n k m i N t : Nat) :=
  let h := Landmark.allBound N t n
  let j := Evaluation.vetCost (2*t+3)
  rowsCost n k h j m i N t+visitCost (bound n k m N t)
    ((Fields.screenTestCost k+12)*(Completion.Payload.landSize N t n+1))+10

theorem send_spec (z : Describes I cfg u z₁ g) (wp : 0 < cfg.width)
    (mem : g ∈ Landmarks.guesses I cfg.k) (y : 2*cfg.k+5 ≤ k)
    (r : Holds k p cfg.width) (s : Holds k a (Accuracy.extent I cfg.width))
    (f : Holds k q (cfg.step I.vertices.length))
    (pr : Paired (Forest.Two (Forest.gridWidth k)) zs (Evaluation.localGrid cfg I u v))
    (num : (Evaluation.localGrid cfg I u v).length ≤ gridCount k) :
    let n := I.vertices.length
    let m := cfg.ticks n
    let z₀ := send n k m cfg.idx cfg.n cfg.k u v p a q zs z₁
    let z₂ := Evaluation.guessPaths cfg I u v (Evaluation.localGrid cfg I u v) g
    z₀.out = z₂.out ∧ z₀.work ≤ sendCost n k m cfg.idx cfg.n cfg.k ∧
      z₂.out.length ≤ bound n k m cfg.n cfg.k := by
  unfold Describes at z
  have ok := Evaluation.guess_lists wp mem u v
  obtain ⟨o,c,l⟩ := rows_spec z.data z₁.ok ok y r s f (Evaluation.vetCost (2*cfg.k+3)) pr num
  have cost := visit_work (f:=lower k z₁.packet) (m:=(Fields.screenTestCost k+12)*
      (Completion.Payload.landSize cfg.n cfg.k I.vertices.length+1)) (fun e m =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Completion.Payload.all ok.counted m))) l
  simp only [send,z.guess,Evaluation.guess_paths_eq,Landmarks.Guess.paths]
  rw [o]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add c cost) _,?_⟩
  · simp only [visit_out,lower,z.restore]
  rw [List.length_map]
  exact l

end Marked

end Orienteering.Binary
