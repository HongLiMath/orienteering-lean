import Orienteering.BandAxisLayoutCost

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


/-- In each generated zone the only two scans in a vertex test
are over an anchor list and a list of centres in one ball. -/
def ZoneLists (I : Instance V) (M : Nat) (d : Layout V) : Prop :=
  ∀ j ∈ d.groups, ∃ g, ∃ Z c : List V, Z.length ≤ M ∧ c.length ≤ M ∧
    j.zone = Carve.area I g Z c

theorem layout_lists (I : Instance V) (g : Rat) (D H : Nat)
    (gap : V × V → Gap.Slot V) (y : V) (p : V → Rat) (f : Rat)
    (z : anchors.length ≤ M) (ok : ∀ q ∈ ps, Short M q) :
    ZoneLists I M (layout I g D H anchors gap y p f ps) := by
  induction ps with
  | nil => simp [ZoneLists,layout,Layout.groups]
  | cons t ps ih =>
    obtain ⟨s,b⟩ := List.forall_mem_cons.mp ok
    specialize ih b
    cases t with
    | gap => exact ih
    | win x plan ds =>
      intro j hj
      rw [layout,Layout.groups,List.mem_append] at hj
      rcases hj with h|h
      · obtain ⟨c,hc,rfl⟩ := (Carve.job_mem.mp h).1
        have ball := (balls_le I (10*g) D H plan.starts.length s.1).2
        rw [balls_eq] at ball
        exact ⟨g,anchors,c,z,ball _ hc,rfl⟩
      exact ih j h

theorem query_lists (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β)
    (mem : u ∈ (build c I a b g β ρ nn).queries) :
    @ZoneLists u.task.U u.task.eq u.task.data c.M u.layout := by
  change u ∈ allQueries c I _ _ a g β nn at mem
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  have ok := (guess_mem I).mp m
  simp only [item,request,queryOf,board,job]
  exact layout_lists _ _ _ _ _ _ _ _ ok.1 ok.2.2.2

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
