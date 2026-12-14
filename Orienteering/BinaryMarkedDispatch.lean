import Orienteering.BinaryMarkedSend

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

def dispatch (n k m i N t : Nat) (u v : V) (p a q : Fraction) (cs : List (Checked k V)) :=
  let x := Forest.pricePairs k (cs.map (job u v)) a q m
  let z := many (send n k m i N t u v p a q x.out) cs
  (⟨z.out,x.work+z.work+32*(k+1)*(cs.length+1)⟩ : Eval _)

def dispatchCost (n k m i N t : Nat) :=
  Forest.pairsCost k+manyCost k (sendCost n k m i N t) (bound n k m N t)+32*(k+1)*(k+1)

theorem dispatch_spec (z : Paired (Describes I cfg u) cs (Landmarks.guesses I cfg.k))
    (wp : 0 < cfg.width) (y : 2*cfg.k+5 ≤ k)
    (r : Holds k p cfg.width) (s : Holds k a (Accuracy.extent I cfg.width))
    (f : Holds k q (cfg.step I.vertices.length)) (t : cfg.ticks I.vertices.length ≤ k)
    (num : Landmarks.guessCount I.vertices.length cfg.k ≤ k) (v : V) :
    let n := I.vertices.length
    let m := cfg.ticks n
    let z₀ := dispatch n k m cfg.idx cfg.n cfg.k u v p a q cs
    z₀.out = cfg.walks I u v ∧ z₀.work ≤ dispatchCost n k m cfg.idx cfg.n cfg.k := by
  have h := jobs z y v
  have l := Nat.le_trans (Landmarks.guesses_bound I cfg.k) num
  have e : (cfg.jobs I u v).length ≤ k := by rw [Landmarks.Config.jobs,List.length_map];exact l
  obtain ⟨d,c⟩ := h.pairs_spec s f t e
  have o := Nat.le_trans (neighbor_length _)
    (grid_count (h.params t e) (Accuracy.extent I cfg.width) (cfg.step I.vertices.length))
  have size := Nat.le_trans (Nat.le_of_eq z.length) l
  let n := I.vertices.length
  let m := cfg.ticks n
  let x := Forest.pricePairs k (cs.map (job u v)) a q m
  have b := Queries.paired_collect (f:=send n k m cfg.idx cfg.n cfg.k u v p a q x.out)
    (g:=Evaluation.guessPaths cfg I u v (Evaluation.localGrid cfg I u v))
    (m:=sendCost n k m cfg.idx cfg.n cfg.k) (k:=bound n k m cfg.n cfg.k)
    z l (fun _ _ mem p₀ => send_spec p₀ wp mem y r s f d o)
  refine ⟨b.1.trans ?_,Nat.add_le_add (Nat.add_le_add c b.2)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ size))⟩
  simp only [Evaluation.collect_out,Evaluation.guess_paths_eq,Landmarks.Config.walks]

end Marked

end Orienteering.Binary
