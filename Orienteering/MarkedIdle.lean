import Orienteering.CompletionIntegral
import Orienteering.LeafCatalog

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

open Prune.Path
variable {S M : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}


/-- Properties shared by the intermediate trees in a rule change.
An idle leaf is now allowed, but it must contain the next deletion. -/
structure During (I : Instance V) (A : V → Bool) (H : Pairs V) (fs : List (Frame V))
    (xs : List V) (v : V) : Prop where
  pins : ∀ ⦃u⦄, A u = true → u ∈ xs
  used : ∀ ⦃u⦄, onPath H u → u ∈ xs
  pres : ∀ D, Connected (finish I H fs).graph full D →
    Connected (finish I H fs).graph (members xs) D
  mark : ∀ ⦃D⦄, Rule fs D → ¬ hits (onPath H) D →
    Leaf (finish I H fs).graph (members xs) D → D v

theorem marked_idle (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x) (m : d ∈ fs) (S : Region V) :
    let ac := groups d.before (members xs) true
    let cold := idle d.before H (members xs)
    2*cold.length + 2*chainUnit ac v S ≤ mass (crossing d.before (real I H fs xs)) cold + 2 := by
  let cold := idle d.before H (members xs)
  let es := crossing d.before (real I H fs xs)
  let G := (finish I H fs).graph
  have all (D) (md : D ∈ cold) :
      Boundary G (members xs) es D ∧ (Leaf G (members xs) D → D v) := by
    obtain ⟨inG,no⟩ := List.mem_filter.mp md
    obtain ⟨r,_,met,off,rfl⟩ := in_groups.mp inG
    have rule := (hist.snapshot m).cold r (by simp at off; exact off)
    have unused := of_decide_eq_true no
    have conn := p.pres _ (tree hist H span).spanning
    exact ⟨real_boundary conn (p.pins fixed) (hist.safe fixed rule) met unused,p.mark rule unused⟩
  have sub : cold.Sublist (groups d.before (members xs) false) := List.filter_sublist
  have nd := List.nodup_append.mp (partition_nodup (F := members xs) (hist.snapshot m).sound)
  have apart := partition_apart d.before (members xs)
  have part : Apart cold := fun _ _ a b => apart
    (List.mem_append.mpr (.inr (sub.subset a))) (List.mem_append.mpr (.inr (sub.subset b)))
  dsimp only
  unfold chainUnit
  split
  · next on =>
    obtain ⟨B,mb,bv,_⟩ := on
    have lb : 2*cold.length ≤ mass es cold := by
      apply twice
      intro D md
      apply Nat.le_of_not_lt
      intro low
      have dv := (all D md).2 ((all D md).1.only low)
      exact apart (List.mem_append.mpr (.inl mb)) (List.mem_append.mpr (.inr (sub.subset md)))
        (nd.2.2 B mb D (sub.subset md)) bv dv
    exact Nat.add_le_add_right lb 2
  have le := idle_mass (v := v) (nd.2.1.sublist sub) part
    (fun D md => (all D md).1) (fun D md => (all D md).2)
  dsimp only [cold,es] at le
  omega

theorem marked_degree (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) (S : Region V) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) +
      2*chainUnit (groups d.before (members xs) true) v S ≤
      2 * (counted d.before H anchors (members xs)).length := by
  obtain ⟨w,r⟩ := stage hist H m
  have size := rank p.pres (p.pins fixed) r
    (representatives p.pins (hist.snapshot m).sound r paths)
  rw [List.length_map,List.length_append] at size
  have ub := incidence_raw (hist.snapshot m).sound H fs xs
  have lb := marked_idle hist p fixed span m S
  dsimp only at ub lb
  omega

end

end Orienteering.Growth.Completion
