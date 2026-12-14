import Orienteering.BinaryMarkedDispatch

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

variable {a₀ : Fields.Numbers}

def width (n k t : Nat) := k+Landmarks.guessCount n t

def Ready (T : Tables V) (n k t : Nat) (u : V) (a : Fields.Numbers) :=
  let w := width n k t
  Sound w (items T w t u a.width a.top).out

theorem ready (z : Data k T I B) (r : Fields.Correct k I R cfg a₀) (u : V) :
    Ready T I.vertices.length k cfg.k u a₀ := by
  have f : k ≤ width I.vertices.length k cfg.k := Nat.le_add_right ..
  exact sound (items_spec (Mixing.widen z f) (r.width.mono f) (r.top.mono f) u).1

def execute (T : Tables V) (n k m i N t : Nat) (u v : V) (a : Fields.Numbers)
    (ok : Ready T n k t u a) :=
  let w := width n k t
  let ps := items T w t u a.width a.top
  let z := dispatch n w m i N t u v a.width a.top a.mesh (check w ps.out ok)
  (⟨z.out,ps.work+z.work+16*(ps.out.length+1)⟩ : Eval _)

def executeCost (cfg : Landmarks.Config) (n k : Nat) :=
  let w := width n k cfg.k
  itemsCost n w cfg.k+dispatchCost n w (cfg.ticks n) cfg.idx cfg.n cfg.k+16*(w+1)

theorem execute_spec (z : Data k T I B) (r : Fields.Correct k I R cfg a₀)
    (wp : 0 < cfg.width) (u v : V) (ok : Ready T I.vertices.length k cfg.k u a₀) :
    let n := I.vertices.length
    let x := execute T n k (cfg.ticks n) cfg.idx cfg.n cfg.k u v a₀ ok
    x.out = cfg.walks I u v ∧ x.work ≤ executeCost cfg n k ∧
      (cfg.walks I u v).length ≤ cfg.walkCount n := by
  have f : k ≤ width I.vertices.length k cfg.k := Nat.le_add_right ..
  have b : Landmarks.guessCount I.vertices.length cfg.k ≤ width I.vertices.length k cfg.k :=
    Nat.le_add_left ..
  obtain ⟨p,t⟩ := items_spec (Mixing.widen z f) (r.width.mono f) (r.top.mono f) u
  have num := Nat.le_trans (Nat.le_of_eq p.length) (Nat.le_trans (Landmarks.guesses_bound I cfg.k) b)
  obtain ⟨e,w⟩ := dispatch_spec (checked p ok) wp (Nat.le_trans r.pins f)
    (r.width.mono f) (r.top.mono f) (r.mesh.mono f) (Nat.le_trans r.ticks f) b v
  exact ⟨e,Nat.add_le_add (Nat.add_le_add t w)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ num)),Landmarks.Config.walk_count wp I u v⟩

end Marked

end Orienteering.Binary
