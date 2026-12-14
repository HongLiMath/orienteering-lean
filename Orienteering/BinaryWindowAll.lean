import Orienteering.BinaryWindowMatch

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

def all (par : Parameters) (T : Tables V) (k w : Nat) (L : DP.Labels V) (m : Nat)
    (o : V) (p q : Fraction) :=
  let gs := enumerateGuesses T.vertices par
  let ids := List.range m
  let t := many (fun i =>
    many (fun j =>
      many (fun y => byGuess par T k w L m i j o y p q gs.out)
        T.vertices) ids) ids
  (⟨t.out,gs.work+t.work+8*(m+1)⟩ : Eval _)

def allCost (par : Parameters) (k w n m : Nat) :=
  let u := count par n
  let a := manyCost n (guessCost par k w n m) u
  let b := manyCost m a (n*u)
  enumerationCost par n+manyCost m b (m*(n*u))+8*(m+1)

def volume (par : Parameters) (n m : Nat) :=
  m*(m*(n*count par n))

theorem all_spec (d : Data k T I B) (u : Enough par k w) (e : Holds k p g)
    (v : Holds k q β) (b : ∀ i, (L.past i).length ≤ k) (o : V) (nn : 0 ≤ β) (m : Nat) :
    Matches w (allCost par k w I.vertices.length m) (volume par I.vertices.length m)
      (all par T k w L m o p q) (Evaluation.allRequests par I L m o g nn) := by
  have len : (List.range m).length ≤ m := Nat.le_of_eq List.length_range
  have z := match_many len (fun i _ =>
    match_many len (fun j _ =>
      match_many (Nat.le_refl I.vertices.length) (fun y _ => by_guess d u e v b o y nn m i j)))
  obtain ⟨gs,c,_⟩ := enumeration I par
  simp only [all,d.vertices,gs,Evaluation.allRequests,(generate_eq ..).1]
  exact ⟨z.valid,Nat.add_le_add_right (Nat.add_le_add c z.work) _,z.count⟩

end Windows

end Orienteering.Binary
