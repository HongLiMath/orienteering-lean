import Orienteering.BinaryPlainDispatch

namespace Orienteering.Binary

namespace Plain
open Bits Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Param
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A : V → Bool} {orig u v z : V}
    {π : Fraction × Fraction} {θ : Rat × Rat} {zs₀ : List (Fraction × Fraction)}
    {js : List Forest.InputJob} {ps : List Param.Job}
variable {z₀ : Packet V} {r₀ : Evaluation.Plain V} {port : Port V}
    {ports : List (Port V)} {us : List (Packet V)} {rs : List (Evaluation.Plain V)}
variable {cs : List (Checked k V)} {book : Book V}
variable {cfg : Landmarks.Config} {a₀ : Fields.Numbers}

def width (cfg : Landmarks.Config) (n k : Nat) := k+cfg.localCount n+2

theorem derive (d : Data k T I B) (a : Fields.Correct k I R cfg a₀) (orig v : V) :
    let n := I.vertices.length
    let book := cfg.wholeBook I orig v R
    let w := width cfg n k
    let z := items T w orig v a₀.rad a₀.lim book.ports
    let y := Evaluation.plainItems I orig v R book.limit book.ports
    Paired (Valid w) z.out y.out ∧ z.work ≤ itemsCost w n (cfg.portCount n+2) ∧
      y.out.length ≤ w := by
  let n := I.vertices.length
  let w := width cfg n k
  have e : k ≤ w := by unfold w width;omega
  obtain ⟨x,t,u⟩ := items_spec (Mixing.widen d e) (a.rad.mono e) (a.lim.mono e) orig v
    (fun _ => Evaluation.large_past cfg I orig v R) (Nat.add_le_add_right (cfg.port_count I orig v R) 2)
  exact ⟨x,t,Nat.le_trans u (show cfg.localCount n ≤ w by unfold w width;omega)⟩

def Ready (w : Nat) (T : Tables V) (orig v : V) (a : Fields.Numbers) (ports : List (Port V)) :=
  Sound w (items T w orig v a.rad a.lim ports).out

theorem ready (d : Data k T I B) (a : Fields.Correct k I R cfg a₀) (orig v : V) :
    Ready (width cfg I.vertices.length k) T orig v a₀ (cfg.wholeBook I orig v R).ports :=
  sound (derive d a orig v).1

def execute (T : Tables V) (w n : Nat) (orig v : V) (a : Fields.Numbers)
    (ports : List (Port V)) (h : Ready w T orig v a ports) :=
  let z := items T w orig v a.rad a.lim ports
  let y := dispatch w (Accuracy.times n) a.lim a.step (check w z.out h)
  (⟨y.out,z.work+y.work+16*(z.out.length+1)⟩ : Eval _)

def executeCost (cfg : Landmarks.Config) (n k : Nat) :=
  let w := width cfg n k
  itemsCost w n (cfg.portCount n+2)+dispatchCost n w (Accuracy.times n)+16*(w+1)

end Plain

end Orienteering.Binary
