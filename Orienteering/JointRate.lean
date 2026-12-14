import Orienteering.JointDegree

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
  {h : History I A lam fs s} {P : Region V → Prop}

theorem rate (hist : History I A lam fs s) (fixed : A x = true)
    (span : ∀ z, s.rep z = s.rep x) (paths : Claim I A H P)
    (incl : ∀ z, A z = true → X z) (merged : Merged q H)
    (cut : Truncation J (enlarge A q X) B) (within : Prune.Sub (members xs) B)
    (p : Pending I A H fs xs v u) (on : OnTime A H q u)
    (alive : v ∈ xs) (avoid : ¬ S x) (m : d ∈ fs)
    {k : Nat} (ok : Later q d.before ∨ k = 1) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (amount P) +
      2*period d.before d.move.1 (surrounds X) ≤
      2*period d.before d.move.1 (met (members xs)) +
      2*period d.before d.move.1 (weightOf (lost J)) + 3*(k : Rat)*d.move.1 := by
  have a := hist.snapshot m
  have nn := a.delay
  have loss := lost_pos d.before nn J
  have xx := incl x fixed
  have root := p.pins fixed
  have cap := common_time a.sound fixed xx nn
  rcases ok with le | rfl
  · have nnk : 0 ≤ (k : Rat) := Rat.natCast_nonneg
    have pad := Rat.mul_nonneg (show 0 ≤ 3*(k : Rat) by grind) nn
    have here : OnTime A H d.before u := by
      obtain ⟨j,m,e⟩ := on
      exact ⟨_,m,le e⟩
    have bound := pending_rate hist p fixed span paths m (k := 0) (.inl here) alive S
    simp only [show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,Rat.add_zero] at bound
    by_cases late : Prune.Sub X (d.before.cell x)
    · by_cases good : SharedActive J d.before (members xs)
      · have sub := cut.least _ (root_shared a.sound fixed root good) (enlarge_sub le incl late)
        have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
          fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
        obtain ⟨zero,off⟩ := after_truncation d.move.1 (within.trans sub) alive avoid kept
        have cover := common_le _ nn d.before (F := members xs) root xx
        rw [zero,off,no_credit le merged paths]
        grind
      have wait := lost_delay hist m good
      grind
    rw [common_none _ late xx]
    grind
  have bound := pending_rate hist p fixed span paths m (k := 1) (.inr (by decide)) alive S
  simp only [show ((1 : Nat) : Rat) = 1 from rfl,Rat.one_mul] at bound ⊢
  grind

end
end Joint

end Restricted

end Orienteering.Growth.Completion
