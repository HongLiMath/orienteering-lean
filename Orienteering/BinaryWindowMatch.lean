import Orienteering.BinaryWindowGuesses

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}
variable {ps : List (Part V)} {dev : V → Rat} {gap : V × V → Gap.Slot V} {offset : Rat}
    {jobs₀ : List (Group V)} {d₀ : Layout V} {sched : Movement.Schedule V}
    {plan : Carve.Plan V}
open Growth.Completion.Restricted.Series.Loops
open Evaluation (Request prepareItem)
variable {s₀ : Settings V} {L : DP.Labels V} {α ω : Nat} {req : Request V}
variable {gs : List (Guess V)} {ports : List (Growth.Completion.Restricted.Series.Loops.Port V)} {us : List (Queries.Packet V)}
    {rs : List (Request V)} {r₀ : V} {ρ : Rat}

structure Matches (w c m : Nat) (z : Eval (List (Queries.Packet V)))
    (r : Meter.Result (List (Request V))) : Prop where
  valid : Paired (Queries.Valid w) z.out r.out
  work : z.work ≤ c
  count : r.out.length ≤ m

theorem match_many {X : Type} {ls : List X} {f : X → Eval (List (Queries.Packet V))}
    {r : X → Meter.Result (List (Request V))} (e : ls.length ≤ n)
    (h : ∀ x ∈ ls, Matches w c m (f x) (r x)) :
    Matches w (manyCost n c m) (n*m) (many f ls) (Evaluation.collect r ls) := by
  obtain ⟨a,b,t⟩ := many_spec (f:=f) (g:=fun x=>(r x).out) (Q:=Queries.Valid w)
    (m:=c) (k:=m) (xs:=ls) (fun x hx =>
      ⟨(h x hx).valid,(h x hx).work,(h x hx).count⟩)
  constructor
  · rw [Evaluation.collect_out]
    exact a
  · exact Nat.le_trans b (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) 1)
  · rw [Evaluation.collect_out]
    exact Nat.le_trans t (Nat.mul_le_mul_right _ e)

def byGuess (par : Parameters) (T : Tables V) (k w : Nat) (L : DP.Labels V)
    (m i j : Nat) (o y : V) (p q : Fraction) (gs : List (Guess V)) :=
  let z := visit (issue par T k w o (L.vertex i) y p q (L.past i) (L.past j) i j) gs
  (⟨z.out,z.work+64*(m+1)⟩ : Eval _)

def guessCost (par : Parameters) (k w n m : Nat) :=
  visitCost (count par n) (issueCost par k w)+64*(m+1)

theorem by_guess (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (b : ∀ i, (L.past i).length ≤ k) (o y : V) (nn : 0 ≤ β) (m i j : Nat) :
    let gs := guesses I par.M par.U
    Matches w (guessCost par k w I.vertices.length m) (count par I.vertices.length)
      (byGuess par T k w L m i j o y p q gs)
      (Meter.walk (prepareItem par I L i j o y g nn m) gs) := by
  have z := guesses_count I par.M par.U
  have h := fun t ht => issue_spec d u e v (guess:=t) ((guess_mem I).mp ht) (b i) (b j) o y nn m
  constructor
  · rw [Meter.walk_out]
    exact visit_same (fun t ht => (h t ht).1)
  · exact Nat.add_le_add_right (visit_work (fun t ht => (h t ht).2) z) _
  · rw [Meter.walk_out,List.length_map]
    exact z

end Windows

end Orienteering.Binary
