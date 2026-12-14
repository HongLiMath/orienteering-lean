import Orienteering.JointClaim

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

namespace Joint
open Classical Virtual
noncomputable section
variable {H' K : Pairs V} {ls ms vs' : List V} {δ : Rat}
  {h : History I A lam fs s} {P : Region V → Prop} {k : Nat}

/-- At a growth record, start at the permanent vertex serving a
prescribed component. If its cell is also credited, follow the
certificate to a cell that is still counted. -/
theorem reps (pins : ∀ ⦃v⦄, A v = true → v ∈ xs) (a : Sound I A q) (r : Stage I H fs q w)
    (c : Claim I A H P) :
    Represents w (members xs) (((keep q P (members xs)) ++
      idle q H (members xs)).map (liftCell w)) := by
  let cs := keep q P (members xs) ++ idle q H (members xs)
  constructor
  · intro D m
    obtain ⟨C,mc,rfl⟩ := List.mem_map.mp m
    have sub : cs.Sublist (groups q (members xs) true ++ groups q (members xs) false) :=
      List.Sublist.append List.filter_sublist List.filter_sublist
    obtain ⟨u,_,_,rfl⟩ := in_partition.mp (sub.subset mc)
    exact ⟨u,lifted r u⟩
  intro v mv
  by_cases touched : hits (onPath H) (q.cell v)
  · obtain ⟨u,used,eq⟩ := touched
    obtain ⟨z,_,az,conn⟩ := c.paths u used
    have witness : ∃ y, A y ∧ ¬ P (q.cell y) ∧ w.name z = w.name y := by
      by_cases paid : P (q.cell z)
      · exact c.live q w.name r.cell r.virtual z paid
      exact ⟨z,az,paid,rfl⟩
    obtain ⟨y,ay,notPaid,k⟩ := witness
    have rep : q.cell y ∈ cs := List.mem_append.mpr (.inl
      (List.mem_filter.mpr ⟨live_cell a (F := members xs) (pins ay) ay,decide_eq_true notPaid⟩))
    exact ⟨_,List.mem_map.mpr ⟨q.cell y,rep,rfl⟩,y,rfl,
      (r.cell eq).symm.trans ((r.virtual conn).trans k)⟩
  have rep : q.cell v ∈ cs := by
    apply List.mem_append.mpr
    rcases List.mem_append.mp (covers a mv) with m | m
    · exact .inl (List.mem_filter.mpr ⟨m,decide_eq_true fun disc => touched (c.touched disc)⟩)
    exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true touched⟩)
  exact ⟨_,List.mem_map.mpr ⟨q.cell v,rep,rfl⟩,v,rfl,rfl⟩

omit [DecidableEq V] in
theorem count_paid (P : Region V → Prop) (cs : Cells V) :
    ((cs.filter fun D => decide (¬ P D)).length : Rat) +
      total (amount P) cs = cs.length := by
  induction cs with
  | nil => simp [total,Rat.add_zero]
  | cons D cs ih =>
    by_cases a : P D <;>
      simp only [List.filter_cons,decide_eq_true_eq,total,amount,a,not_true_eq_false,
        not_false_eq_true,if_true,if_false,List.length_cons,Rat.natCast_add] <;> grind

end
end Joint

end Restricted

end Orienteering.Growth.Completion
