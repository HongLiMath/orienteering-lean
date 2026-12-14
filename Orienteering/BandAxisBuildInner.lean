import Orienteering.BandAxisDispatch


namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}


open Virtual
variable {choices leftSide rightSide pool₀ bank₀ : List (List (Trip V))} {E P Z F₀ : Nat}

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}
    {ports : List (Port V)} {draft : Draft V} {offers : List (Proposal V)}


def buildInner (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :=
  let p := computePorts c I a g ρ nn
  let t := draw I a b p.out [] (proposalsAt c I a b g nn)
  (⟨(p.out,t.out),p.work+t.work+6⟩ : Result _)

def innerWork (c : Parameters) (N : Nat) :=
  portCost c N+drawCost N (stateBound c N) (arcCap c N) (traceCap c N) (proposalsCost c N)+6

set_option maxHeartbeats 360000 in
theorem inner_spec (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :
    let z := build c I a b g β ρ nn
    let t := buildInner c I a b g ρ nn
    t.out = (extraPorts c I a g β ρ nn,z.ports,z.network I a b) ∧
      t.work ≤ innerWork c I.vertices.length := by
  intro z t
  let d : Draft V := ⟨extraPorts c I a g β ρ nn,[],z.queries,z.limit,z.mesh,z.times⟩
  have w := proposals_spec c I a b g ρ nn
  have eq := draw_eq I a b d w.1
  have le := draw_le I a b d (inner_card c I a b g ρ nn) w.1 w.2.work
  simp only [t,buildInner,ports_eq]
  exact ⟨congrArg (Prod.mk (extraPorts c I a g β ρ nn)) eq,
    Nat.add_le_add_right (Nat.add_le_add (ports_le c I a g ρ nn) le) _⟩

theorem inner_work_poly (c : Parameters) : Poly (innerWork c) :=
  let w := draw_poly input (stateBound_poly c) (arcs_poly c) (trace_poly c) (proposals_poly c)
  ((port_cost_poly c).plus w).plus (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
