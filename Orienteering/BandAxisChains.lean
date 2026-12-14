import Orienteering.BandAxisShort

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

/-- Intermediates proving connectivity may have been discarded.
Replace such a vertex by one sample covering it. Two samples meeting
at that vertex can then be joined directly at the same time. -/
theorem transfer_chain (tp : 0 ≤ t) (h : Cuts.Chains I t S)
    (dist : ∀ u ∈ S, ∀ v ∈ S, I.d u v ≤ 2*t → J.d u v ≤ 2*t) :
    Cuts.Chains J t S := by
  have pick (v : V) : ∃ u : V, (v ∈ S → u = v) ∧
      (Cuts.Nearby I t S v → u ∈ S ∧ I.d u v ≤ t) := by
    by_cases m : v ∈ S
    · exact ⟨v,fun _ => rfl,fun _ => ⟨m,by rw [I.diag]; exact tp⟩⟩
    by_cases near : Cuts.Nearby I t S v
    · obtain ⟨u,mem,le⟩ := near
      exact ⟨u,fun k => (m k).elim,fun _ => ⟨mem,le⟩⟩
    exact ⟨v,fun _ => rfl,fun k => (near k).elim⟩
  let r (v : V) := (pick v).choose
  have fix (v : V) (m : v ∈ S) : r v = v := (pick v).choose_spec.1 m
  intro A pins u mu v mv
  let marked := fun x => decide (x ∈ S)
  have move {x y : V} (rel : Cuts.Together I marked t x y) :
      Cuts.Together J A t (r x) (r y) := by
    induction rel with
    | refl x => exact .refl _
    | @ball x y hx le =>
      have m : x ∈ S := of_decide_eq_true hx
      obtain ⟨my,d⟩ : r y ∈ S ∧ I.d (r y) y ≤ t :=
        (pick y).choose_spec.2 ⟨_,m,le⟩
      rw [fix x m]
      apply Cuts.Together.link (pins x m) (pins _ my)
      apply dist _ m _ my
      have tri := I.triangle x y (r y)
      rw [I.symm y (r y)] at tri
      grind
    | @link x y hx hy le =>
      have mx : x ∈ S := of_decide_eq_true hx
      have my : y ∈ S := of_decide_eq_true hy
      rw [fix x mx,fix y my]
      exact .link (pins _ mx) (pins _ my) (dist _ mx _ my le)
    | symm _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
  have rel := move (h marked (fun _ m => decide_eq_true m) u mu v mv)
  rw [fix _ mu,fix _ mv] at rel
  exact rel

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
