import Orienteering.BinaryWindowPorts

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

theorem ready (d : Data k T I B) (v : Holds k p g)
    (a : Holds k q β) (par : Parameters) (o y : V) (ρ : Rat) (nn : 0 ≤ β) :
    Sound (precision par T.vertices.length k)
      (fromPorts par T k o y p q (build par I o y g β ρ nn).ports).out := by
  rw [d.vertices]
  exact sound (from_ports d v a par o y ρ nn).valid

def deliver (par : Parameters) (n k : Nat) (p : Fraction)
    (us : List (Queries.Packet V)) (ok : Sound (precision par n k) us) :=
  let w := precision par n k
  let t := grid par n k p
  let ps := check w us ok
  let z := Queries.dispatch par w n ps t.out.1 t.out.2
  (⟨z.out,t.work+z.work+8*(us.length+1)⟩ : Eval _)

def deliveryCost (par : Parameters) (n w : Nat) :=
  gridCost w+Queries.dispatchCost par w n+8*(w+1)

theorem deliver_spec (v : Holds k p g) (par : Parameters) (I : Instance V)
    (o y : V) (ρ : Rat) (nn : 0 ≤ β)
    (a : Paired (Queries.Valid (precision par I.vertices.length k)) us
      (Queries.requests par I o y g ρ nn).out)
    (ok : Sound (precision par I.vertices.length k) us) :
    let z := deliver par I.vertices.length k p us ok
    z.out = Evaluation.emitted (build par I o y g β ρ nn) ∧
    z.work ≤ deliveryCost par I.vertices.length (precision par I.vertices.length k) := by
  have h := checked a ok
  have eq := Queries.requests_eq par I o y g ρ nn
  have c := (book_size par I o y g ρ nn).2.1
  rw [← eq,List.length_map] at c
  have num : (Queries.requests par I o y g ρ nn).out.length ≤ precision par I.vertices.length k :=
    Nat.le_trans c (Nat.le_add_left ..)
  have m : countAt par I.vertices.length ≤ precision par I.vertices.length k := by
    unfold precision
    omega
  obtain ⟨r,t,b⟩ := grid_spec v par I.vertices.length
  obtain ⟨e,u⟩ := Queries.dispatch_book h eq (fun _ z=>Evaluation.shape par I o y g ρ nn z)
    (fun _ z=>Evaluation.query_depth par I o y g ρ nn z) r t rfl m num
  have len := Nat.le_trans (Nat.le_of_eq a.length) num
  exact ⟨e,Nat.add_le_add (Nat.add_le_add b u) (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))⟩

end Windows

end Orienteering.Binary
