import Orienteering.CompletionPrune
import Orienteering.CompletionAnchor

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

theorem cuts_iff :
    (i,j) ∈ crossing q (real I H fs xs) ↔ (i,j) ∈ (finish I H fs).links ∧ i ∈ xs ∧ j ∈ xs ∧
      (seed I H).name i ≠ (seed I H).name j ∧ q.rep i ≠ q.rep j := by
  rw [crossing,List.mem_filter,real_iff,decide_eq_true_eq]
  grind

theorem real_boundary (conn : Connected (finish I H fs).graph (members xs) full)
    (root : x ∈ xs) (away : ¬ q.cell y x) (met : hits (members xs) (q.cell y))
    (unused : ¬ hits (onPath H) (q.cell y)) :
    Boundary (finish I H fs).graph (members xs) (crossing q (real I H fs xs)) (q.cell y) := by
  obtain ⟨z,mz,cz⟩ := met
  obtain ⟨u,v,c,_⟩ := conn (q.cell y) z x mz trivial root trivial cz away
  refine ⟨⟨u,v,c⟩,?_⟩
  rintro i j ⟨mi,mj,ci,cj,edge⟩
  have sep : q.rep i ≠ q.rep j := fun eq => cj (eq.symm.trans ci)
  have pay : (seed I H).name i ≠ (seed I H).name j :=
    fun eq => unused ⟨i,used (skipped eq edge),ci⟩
  rcases edge with e | e
  · exact .inl (cuts_iff.mpr ⟨e,mi,mj,pay,sep⟩)
  exact .inr (cuts_iff.mpr ⟨e,mj,mi,pay.symm,sep.symm⟩)

open Classical
noncomputable section

def idle (q : State V) (H : Pairs V) (F : Region V) :=
  (groups q F false).filter fun D => decide (¬ hits (onPath H) D)

variable {h : History I A lam fs s} {d : Frame V}

theorem floor_idle (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (m : d ∈ fs) :
    2 * (idle d.before H (members xs)).length ≤
      mass (crossing d.before (real I H fs xs)) (idle d.before H (members xs)) := by
  apply twice
  intro C mc
  obtain ⟨inG,no⟩ := List.mem_filter.mp mc
  obtain ⟨r,_,met,cold,rfl⟩ := in_groups.mp inG
  have rule := (h.snapshot m).cold r (by simp at cold; exact cold)
  have unused := of_decide_eq_true no
  have b := real_boundary (p.connected span) (p.fixed fixed) (h.safe fixed rule) met unused
  exact Nat.le_of_not_lt fun low => p.stable ⟨rule,unused⟩ (b.only low)

theorem incidence_raw (a : Sound I A q) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    let es := crossing q (real I H fs xs)
    mass es (groups q (members xs) true) + mass es (idle q H (members xs)) ≤
      2 * es.length := by
  let ac := groups q (members xs) true
  let rest := idle q H (members xs)
  have sub : (ac ++ rest).Sublist (ac ++ groups q (members xs) false) :=
    List.Sublist.append_left List.filter_sublist _
  have diff : Apart (ac ++ rest) := fun _ _ a b =>
    partition_apart _ _ (sub.subset a) (sub.subset b)
  have ub := mass_le (es := crossing q (real I H fs xs))
    ((partition_nodup a).sublist sub) diff
  rw [mass_append] at ub
  exact ub

theorem incidence (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (m : d ∈ fs) :
    let es := crossing d.before (real I H fs xs)
    mass es (groups d.before (members xs) true) + 2 * (idle d.before H (members xs)).length ≤
      2 * es.length := by
  have ub := incidence_raw (h.snapshot m).sound H fs xs
  exact Nat.le_trans (Nat.add_le_add_left (floor_idle p fixed span m) _) ub
end

end Orienteering.Growth.Completion
