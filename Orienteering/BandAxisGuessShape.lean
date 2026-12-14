import Orienteering.BandAxisOutputCap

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


omit [DecidableEq V] in
theorem clusters (I : Instance V) (g : Rat) (D H n : Nat) (xs : List V) :
    (Carve.pack I g D H n xs).length ≤ n := by
  induction n generalizing xs with
  | zero => simp [Carve.pack]
  | succ n ih =>
    cases xs with
    | nil => simp [Carve.pack]
    | cons x xs =>
      rw [Carve.pack,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem requests {plan : Carve.Plan V} (h : plan.starts.length ≤ M)
    (k : plan.keep.length ≤ M) (I : Instance V) (g : Rat) (D H : Nat) (xs : List V) :
    let jobs := plan.groups I g D H xs
    jobs.length ≤ M ∧ (jobs.flatMap Group.qs).length ≤ M*M := by
  intro jobs
  have num : jobs.length ≤ M := by
    refine Nat.le_trans (List.length_filter_le ..) ?_
    rw [List.length_map]
    exact Nat.le_trans (clusters ..) h
  refine ⟨num,Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ num)⟩
  intro u m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
  exact Nat.le_trans (List.length_filter_le ..) k

theorem dimensions (s : Settings V) (I : Instance V)
    (ok : ∀ v ∈ ps, Short M v) :
    let d := layout I s.g s.D s.H anchors
      (Carve.Band.Boundary.slot s.p s.x s.y s.β) s.y s.p (correction s I) ps
    d.groups.length ≤ ps.length*M ∧ d.units ≤ ps.length*(M*M) ∧
      d.transitions.length ≤ ps.length*M ∧ d.gaps.length ≤ ps.length := by
  induction ps with
  | nil => simp [layout,Layout.groups,Layout.units,Layout.transitions,Layout.gaps]
  | cons t ps ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
    specialize ih rest
    cases t with
    | gap ends =>
      simp only [layout,Layout.groups,Layout.transitions,Layout.units,Layout.gaps,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
    | win x w qs =>
      obtain ⟨h,k,j,_⟩ := h
      obtain ⟨u,v⟩ := requests h k I s.g s.D s.H anchors
      simp only [layout,Layout.groups,Layout.transitions,Layout.units,Layout.gaps,
        List.length_cons,List.flatMap_append,List.length_append,Nat.succ_mul] at ih ⊢
      omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
