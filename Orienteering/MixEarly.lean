import Orienteering.MixRank

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


theorem fragment (hist : History I A lam fs s) (m : d ∈ fs)
    (p : Split J d.before F rest) (md : D ∈ rest) : Piece fs J D := by
  obtain ⟨_,B,mb,j,sub,maximal⟩ := (p.cold D).mp md
  obtain ⟨r,_,_,no,rfl⟩ := in_groups.mp mb
  exact ⟨j,_,(hist.snapshot m).cold r (fun a => Bool.false_ne_true (no.mp a)),sub,maximal⟩

theorem floor (hist : History I A lam fs s) (fixed : A x = true) (m : d ∈ fs)
    (p : Split J d.before (members xs) rest) (h : Step I A H f g xs)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D)
    (pt : Point T f.graph g.graph M (members xs) S v) :
    let ac := groups d.before (members xs) true
    let cold := separate H d.before rest
    let es := leaving (ac ++ cold) (paid I H g xs)
    2*cold.length + 2*chainUnit ac v S ≤ mass es cold + 2 := by
  let ac := groups d.before (members xs) true
  let cold := separate H d.before rest
  let es := leaving (ac ++ cold) (paid I H g xs)
  have all (D) (md : D ∈ cold) :
      Boundary g.graph (members xs) es D ∧ (Leaf g.graph (members xs) D → D v) := by
    obtain ⟨k,_,avoid⟩ := narrow_cold md
    have piece := fragment hist m p k
    have hit := ((p.cold _).mp k).1
    obtain ⟨_,B,r,sub,_⟩ := piece
    exact ⟨boundary h (h.pins fixed) (fun dx => hist.safe fixed r (sub dx)) hit avoid
        (List.mem_append.mpr (.inr md)),pt.allMarks (rules _ (fragment hist m p k) avoid)⟩
  obtain ⟨unique,apart⟩ := combined p H
  obtain ⟨_,nd,diff⟩ := List.nodup_append.mp unique
  have part : Apart cold := fun _ _ a b => apart
    (List.mem_append.mpr (.inr a)) (List.mem_append.mpr (.inr b))
  change 2*cold.length + 2*chainUnit ac v S ≤ mass es cold + 2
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
      exact apart (List.mem_append.mpr (.inl mb)) (List.mem_append.mpr (.inr md))
        (diff B mb D md) bv dv
    exact Nat.add_le_add_right lb 2
  have le := idle_mass (v := v) nd part
    (fun D md => (all D md).1) (fun D md => (all D md).2)
  change 2*cold.length ≤ mass es cold + 1 at le
  omega

theorem early_degree (hist : History I A lam fs s) (fixed : A x = true) (m : d ∈ fs)
    (p : Split J d.before (members xs) rest) (h : Step I A H f g xs)
    (align : Aligned I H d.before f) (paths : Anchored I A H anchors)
    (keep : ∀ D, J D → Closed H D → Connected f.graph full D)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D)
    (pt : Point T f.graph g.graph M (members xs) S v) :
    let ac := groups d.before (members xs) true
    let cold := separate H d.before rest
    let es := leaving (ac ++ cold) (paid I H g xs)
    mass es ac + 2*chainUnit ac v S ≤ 2*(counted d.before H anchors (members xs)).length + 2 := by
  have bound := rank h fixed (hist.snapshot m).sound p align paths (by
    intro D md
    obtain ⟨m,_,out⟩ := narrow_cold md
    exact keep D (p.shared _ (List.mem_append.mpr (.inr m))) (Closed.outside out))
  have low := floor hist fixed m p h rules pt
  obtain ⟨nd,ap⟩ := combined p H
  have high := mass_le (es := leaving (groups d.before (members xs) true ++ separate H d.before rest)
    (paid I H g xs)) nd ap
  rw [mass_append] at high
  dsimp only at low ⊢
  omega


end

end Mix

end Orienteering.Growth.Completion
