import Orienteering.LandmarkSeparation

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}


variable (sizes : Counts I task h₀)

include sizes in
theorem Counts.small (lo : 0 ≤ lam) {f : Landmark.Proposal V} (h : f ∈ task.entries I lam) :
    (task.paths I lam f).length ≤ 4*h₀ := by
  have a := (units_bound _ (sizes lam lo)).2 _ h
  have b := short_count I (task.jobData I lam) task.goal f
  change (arcs (short I (task.jobData I lam) task.goal f)).length ≤ _
  omega

include sizes in
theorem Counts.ends (lo : 0 ≤ lam) :
    (task.ends I lam).length ≤ h₀*blockBound I.vertices.length ∧
    ∀ e ∈ task.ends I lam, e.credit ≤ value I (e.emit ++ [task.plan.y]) := by
  unfold Task.ends
  constructor
  · refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (units_bound _ (sizes lam lo)).1)
    intro f _
    exact (ordinary_size I task.activeSet (reroute task.plan (task.paths I lam f)) lo).1
  intro e me
  obtain ⟨f,_,p⟩ := List.mem_flatMap.mp me
  exact (ordinary_size I task.activeSet (reroute task.plan (task.paths I lam f)) lo).2 _ p

def perPair (N m h : Nat) := h*blockBound N + h*blockBound N + bound N m h

include sizes in
theorem Counts.localList (lo : 0 ≤ l) (le : l ≤ r) (η : Rat) (m : Nat) :
    (task.candidates I l r η m).length ≤ perPair I.vertices.length m h₀ ∧
    ∀ e ∈ task.candidates I l r η m, e.credit ≤ value I (e.emit ++ [task.plan.y]) := by
  have a := sizes.ends lo
  have b := sizes.ends (Rat.le_trans lo le)
  have c := length_bound (A := task.fixed) (width := task.width) (u := task.u) (v := task.v)
    (ys := task.marks) (n := task.pairs) (k := task.samples)
    lo le (sizes l lo) (sizes r (Rat.le_trans lo le)) task.plan m η task.goal
  constructor
  · rw [Task.candidates,List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add a.1 b.1) c.1
  intro e m
  rcases List.mem_append.mp m with k | k
  · exact (List.mem_append.mp k).elim (a.2 _) (b.2 _)
  exact c.2 _ k

include sizes in
theorem Counts.full (mesh : Mesh I task js limit η m) :
    (task.all I js limit η m).length ≤ (grid js limit η m).length * perPair I.vertices.length m h₀ ∧
    ∀ e ∈ task.all I js limit η m, e.credit ≤ value I (e.emit ++ [task.plan.y]) := by
  constructor
  · refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (neighbor_length _))
    rintro ⟨u,v⟩ mem
    have g := local_gap mesh.here (neighbor_pair.mp mem)
    exact (sizes.localList g.low g.order η m).1
  intro e me
  obtain ⟨⟨l,r⟩,mem,h⟩ := List.mem_flatMap.mp me
  have g := local_gap mesh.here (neighbor_pair.mp mem)
  exact (sizes.localList g.low g.order η m).2 _ h

open Poly

theorem per_poly {M : Nat → Nat} (hm : Poly M) (n k : Nat) :
    Poly fun N => perPair N (M N) (allBound n k N) := by
  have blocks : Poly blockBound := (((constant 3).times input).plus (constant 1)).times input
  have a := (all_poly n k).times blocks
  exact (a.plus a).plus (list_poly hm n k)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
