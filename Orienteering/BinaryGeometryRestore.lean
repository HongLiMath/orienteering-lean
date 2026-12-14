import Orienteering.BinaryGeometryAxis

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}
variable {L : DP.Labels V} {test₀ : V → Eval Bool} {A₀ : V → Bool} {α ω : Nat}

def original (x : V) (test bits : V → Eval Bool) (v : V) :=
  let z := move x bits v
  let y := move x test z.out
  (⟨some y.out,z.work+y.work+4⟩ : Eval (Option V))

def originalCost (i j : Nat) := (i+4)+(j+4)+4

omit [DecidableEq V] in
theorem original_spec (p : Checks j test A) (q : Checks i test₀ (available I o x₀ xs β A))
    (v : V) :
    (original x₀ test test₀ v).out = restoreAt I o x₀ xs β A v ∧
      (original x₀ test test₀ v).work ≤ originalCost i j := by
  obtain ⟨e,h⟩ := q.move x₀ v
  obtain ⟨b,u⟩ := p.move x₀ (retract x₀ (available I o x₀ xs β A) v)
  simp only [original,e,b,restoreAt,rep]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add h u) _⟩

def restore (x : V) (test bits : V → Eval Bool) (vs : List V) :=
  visit (fun v => let z := original x test bits v
                  (⟨(v,z.out),z.work+4⟩ : Eval _)) vs

def restoreCost (i j n : Nat) := visitCost n (originalCost i j+4)

omit [DecidableEq V] in
theorem restore_spec (p : Checks j test A) (q : Checks i test₀ (available I o x₀ xs β A))
    (s : ys.length ≤ n) :
    (restore x₀ test test₀ ys).out = Queries.names ys (restoreAt I o x₀ xs β A) ∧
    (restore x₀ test test₀ ys).work ≤ restoreCost i j n := by
  constructor
  · simp only [restore,visit_out,Queries.names,(original_spec p q _).1]
  · exact visit_work (fun v _=> Nat.add_le_add_right (original_spec p q v).2 _) s
end Geometry

end Orienteering.Binary
