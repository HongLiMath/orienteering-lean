import Orienteering.BinaryWindowFlatten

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

def presence (k : Nat) (js : List (Movement.Job V)) (v : V) :=
  someTrue (fun z : Movement.Job V => inList k z.region.allowed v) js

theorem presence_spec (s : I.vertices.length ≤ k) (t : jobs₀.length ≤ m) :
    Checks (Geometry.chooseCost m (findCost k))
      (presence k (jobs₀.map (Queries.encodeJob I.vertices)))
      (fun v => jobs₀.any (fun z => z.zone.allowed v)) := by
  intro x
  induction jobs₀ generalizing m with
  | nil => exact ⟨rfl,by simp [presence,someTrue,Geometry.chooseCost]⟩
  | cons a js ih =>
    cases m with
    | zero => simp at t
    | succ m =>
      obtain ⟨eq,b⟩ := ih (Nat.le_of_succ_le_succ t)
      have r := (Queries.encode_job s a).region.allowed
      have e := (inList_eq k _ x).trans (Flow.flag_bit r x)
      have u := inList_work x r.len
      unfold presence at eq b
      simp only [presence,List.map_cons,someTrue,e,eq,List.any_cons,Geometry.chooseCost,Nat.succ_mul m]
      unfold Geometry.chooseCost at b
      exact ⟨trivial,by omega⟩

def base (k : Nat) (vs : List V) (schedule : Movement.Schedule V) :=
  let js := flatten schedule
  let z := Geometry.choose (presence k js.out) vs
  (⟨z.out,js.work+z.work+4⟩ : Eval _)

def baseCost (k m : Nat) :=
  flatCost m+Geometry.chooseCost k (Geometry.chooseCost (m*m) (findCost k))+4

end Windows

end Orienteering.Binary
