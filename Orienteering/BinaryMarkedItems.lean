import Orienteering.BinaryMarkedGridPoly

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

structure Packet (V : Type) where
  table : Tables V
  guess : Landmarks.Guess V
  restore : V → Option V

structure Valid (k : Nat) (I : Instance V) (cfg : Landmarks.Config) (u : V)
    (z : Packet V) (g : Landmarks.Guess V) : Prop where
  data : Data k z.table (g.data cfg I u) 0
  guess : z.guess = g
  restore : z.restore = g.recover cfg I u
  len : g.marks.length ≤ 2*cfg.k+1

def item (T : Tables V) (k : Nat) (u : V) (p a : Fraction) (g : Landmarks.Guess V) :=
  let z := Fields.screen T k u p a g
  let f := Fields.screenTest T k u g.u p a g.points
  (⟨Packet.mk z.out g (back u (fun x => (f x).out)),z.work+8⟩ : Eval _)

def items (T : Tables V) (k t : Nat) (u : V) (p a : Fraction) :=
  let gs := Fields.guesses T.vertices t
  let z := visit (item T k u p a) gs.out
  (⟨z.out,gs.work+z.work+5⟩ : Eval _)

def itemsCost (n k t : Nat) :=
  Evaluation.guessWork t n+visitCost (Landmarks.guessCount n t) (Fields.screenCost k+8)+5

theorem item_spec (z : Data k T I B) (r : Holds k p cfg.width)
    (s : Holds k a (Accuracy.extent I cfg.width)) (u : V) (mem : g ∈ Landmarks.guesses I cfg.k) :
    let j := item T k u p a g
    Valid k I cfg u j.out g ∧ j.work ≤ Fields.screenCost k+8 := by
  obtain ⟨l,c⟩ := Evaluation.guess_lengths (cnf:=cfg) mem
  obtain ⟨e,t⟩ := Fields.screen_spec z r s u (g:=g) l
  have f := Fields.screen_test z r s u g.u l
  refine ⟨⟨e,rfl,?_,c⟩,Nat.add_le_add_right t _⟩
  have v : (fun x => (Fields.screenTest T k u g.u p a g.points x).out) =
      Landmark.filterAt I u g.u cfg.width g.points := funext fun x => (f x).1
  exact congrArg (back u) v

theorem items_spec (z : Data k T I B) (r : Holds k p cfg.width)
    (s : Holds k a (Accuracy.extent I cfg.width)) (u : V) :
    let j := items T k cfg.k u p a
    Paired (Valid k I cfg u) j.out (Landmarks.guesses I cfg.k) ∧
      j.work ≤ itemsCost I.vertices.length k cfg.k := by
  obtain ⟨e,t,l⟩ := Fields.guesses_spec I cfg.k
  rw [e] at l
  have f := visit_same (f:=item T k u p a) (g:=id) (xs:=Landmarks.guesses I cfg.k)
    (fun _ m => (item_spec z r s u m).1)
  have y := visit_work (f:=item T k u p a) (fun _ m => (item_spec z r s u m).2) l
  rw [List.map_id] at f
  simp only [items,z.vertices,e]
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add t y) _⟩

end Marked

end Orienteering.Binary
