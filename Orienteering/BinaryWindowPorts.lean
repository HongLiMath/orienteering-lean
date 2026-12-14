import Orienteering.BinaryWindowGrid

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

theorem past (par : Parameters) (I : Instance V) (o y : V) (g ρ : Rat) (nn : 0 ≤ β) :
    ∀ u ∈ (build par I o y g β ρ nn).ports, u.past.length ≤ I.vertices.length := by
  intro u h
  change u ∈ borders I o y ++ extraPorts par I o g β ρ nn at h
  rcases List.mem_append.mp h with e|e
  · exact Evaluation.back_size I o y e
  obtain ⟨xy,_,f⟩ := List.mem_flatMap.mp e
  obtain ⟨zs,_,r⟩ := List.mem_flatMap.mp f
  obtain ⟨φ,_,rfl⟩ := List.mem_map.mp r
  exact List.length_filter_le ..

def fromPorts (par : Parameters) (T : Tables V) (k : Nat) (o y : V) (p q : Fraction)
    (ports : List (Growth.Completion.Restricted.Series.Loops.Port V)) :=
  let w := precision par T.vertices.length k
  let l := stateLabels T.vertices o y ports
  all par T k w l (ports.length+2) o p q

theorem from_ports (d : Data k T I B) (v : Holds k p g)
    (a : Holds k q β) (par : Parameters) (o y : V) (ρ : Rat) (nn : 0 ≤ β) :
    let ps := (build par I o y g β ρ nn).ports
    let n := I.vertices.length
    let w := precision par n k
    Matches w (allCost par k w n (ps.length+2)) (volume par n (ps.length+2))
      (fromPorts par T k o y p q ps) (Queries.requests par I o y g ρ nn) := by
  let ps := (build par I o y g β ρ nn).ports
  have b : ∀ i, ((labels I o y ps).past i).length ≤ k :=
    past_size (past par I o y g ρ nn) d.size o y
  simp only [fromPorts,d.vertices]
  exact all_spec d (enough ..) v a b o nn (ps.length+2)

end Windows

end Orienteering.Binary
