import Orienteering.BinaryWindowIssuePoly

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type}
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

open Carve.Band.Boundary.Generate Meter
open Growth.Completion.Restricted.Series.Loops.Regions.Search (generate generateParts)

def partsFrom (vs : List V) (M : Nat) : Meter.Result (List (Part V)) :=
  let edges := productRows Prod.mk vs vs
  let ps := enumerate edges.out M
  let starts := enumerate vs M
  let plans := triples Carve.Plan.mk starts.out ps.out ps.out
  let windows := triples Part.win vs plans.out ps.out
  let rows := prepend Part.gap windows.out edges.out
  ⟨rows.out,edges.work+ps.work+starts.work+plans.work+windows.work+rows.work+10⟩

/-- The underlying enumeration uses lists and constructors only. -/
def enumerateGuesses (vs : List V) (par : Parameters) :=
  let a := partsFrom vs par.M
  let b := enumerate vs par.M
  let c := enumerate vs par.U
  let p := enumerate a.out par.M
  let q := triples Guess.mk b.out c.out p.out
  (⟨q.out,a.work+b.work+c.work+p.work+q.work+9⟩ : Eval _)

def count (par : Parameters) (n : Nat) := guessesBound par.M par.U n

def enumerationCost (par : Parameters) (n : Nat) :=
  Growth.Completion.Restricted.Series.Loops.Regions.Search.cost par.M par.U n

theorem enumeration (I : Instance V) (par : Parameters) :
    let r := enumerateGuesses I.vertices par
    r.out = guesses I par.M par.U ∧ r.work ≤ enumerationCost par I.vertices.length ∧
      r.out.length ≤ count par I.vertices.length := by
  obtain ⟨e,t⟩ := generate_eq I par.M par.U
  have z := guesses_count I par.M par.U
  rw [← e] at z
  exact ⟨e,t,z⟩

end Windows

end Orienteering.Binary
