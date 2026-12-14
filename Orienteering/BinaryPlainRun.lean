import Orienteering.BinaryPlainPoly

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

open Landmarks (settingFor)

/-- The result also carries the scale parameters and the two lists of
states, so the next search can reuse them. -/
def Prepared (d e : Nat) (T : Tables V) (k n : Nat) (u v : V) (p : Fraction) :=
  let h := Fields.prepare d e T k n u v p
  let w := Fields.capacity d e n k
  Ready (width (settingFor d e 0) n w) T u v h.out.1 h.out.2.2

theorem prepared (d e : Nat) (z : Data k T I B) (a : Holds k p R) (u v : V) :
    Prepared d e T k I.vertices.length u v p := by
  obtain ⟨f,_,h,_⟩ := Fields.prepare_spec z a u v d e
  unfold Prepared
  dsimp only
  rw [h]
  exact ready (Mixing.widen z (Fields.capacity_le d e _ _)) f u v

def run (d e : Nat) (T : Tables V) (k n : Nat) (u v : V) (p : Fraction)
    (ok : Prepared d e T k n u v p) :=
  let h := Fields.prepare d e T k n u v p
  let w := Fields.capacity d e n k
  let r := execute T (width (settingFor d e 0) n w) n u v h.out.1 h.out.2.2 ok
  (⟨(h.out,r.out),h.work+r.work+8⟩ : Eval _)

def runCost (d e n k : Nat) :=
  Fields.prepareCost d e n k + executeCost (settingFor d e 0) n (Fields.capacity d e n k)+8

theorem on_ports (z : Data k T I B) (f : Fields.Correct k I R cfg a₀) (u v : V)
    (h : ports = (cfg.wholeBook I u v R).ports)
    (ok : Ready (width cfg I.vertices.length k) T u v a₀ ports) :
    let n := I.vertices.length
    let b := cfg.wholeBook I u v R
    let r := execute T (width cfg n k) n u v a₀ ports ok
    r.out = Evaluation.emitted b ∧ r.work ≤ executeCost cfg n k := by
  subst ports
  exact execute_spec z f u v ok

theorem run_spec (d e : Nat) (z : Data k T I B) (a : Holds k p R) (u v : V)
    (ok : Prepared d e T k I.vertices.length u v p) :
    let c := settingFor d e R
    let n := I.vertices.length
    let w := Fields.capacity d e n k
    let h := run d e T k n u v p ok
    Fields.Correct w I R c h.out.1.1 ∧
      h.out.1.2.1 = (c.draft I u v R).extraPorts ∧
      h.out.1.2.2 = (c.wholeBook I u v R).ports ∧
      h.out.2 = Evaluation.emitted (c.wholeBook I u v R) ∧ h.work ≤ runCost d e n k := by
  obtain ⟨f,x,y,b⟩ := Fields.prepare_spec z a u v d e
  obtain ⟨r,c⟩ := on_ports (Mixing.widen z (Fields.capacity_le d e _ _)) f u v y ok
  exact ⟨f,x,y,r,Nat.add_le_add_right (Nat.add_le_add b c) _⟩

end Plain

end Orienteering.Binary
