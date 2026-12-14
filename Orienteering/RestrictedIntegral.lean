import Orienteering.RestrictedRate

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

open Classical Virtual
noncomputable section


def Clock (fs : List (Frame V)) (q : State V) (t : Rat) :=
  ∃ pre post, fs = pre ++ post ∧ time pre ≤ t ∧ ∀ d ∈ post, Later q d.before

theorem clock (I : Instance V) (A : V → Bool) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) :
    Clock (run I A lam).periods (sample I A lam t) t := by
  obtain ⟨pre,post,b,eq,_,rep,le,more⟩ := sample_split I A nonneg pos
  exact ⟨pre,post,eq,le,fun d m _ _ e => more d m (by rw [rep]; exact e)⟩

theorem sum {g a c j r z : Region V → Rat} (cl : Clock fs q t)
    (ub : ∀ d ∈ fs, ∀ k : Nat, Later q d.before ∨ k = 1 →
      period d.before d.move.1 g + 2*period d.before d.move.1 c + 2*period d.before d.move.1 a +
        2*period d.before d.move.1 j ≤ 2*period d.before d.move.1 r +
        2*period d.before d.move.1 z + 3*(k : Rat)*d.move.1) :
    prices fs g + 2*prices fs c + 2*prices fs a + 2*prices fs j ≤
      2*prices fs r + 2*prices fs z + 3*t := by
  obtain ⟨pre,post,rfl,le,later⟩ := cl
  induction pre generalizing t with
  | nil =>
    change (0 : Rat) ≤ t at le
    simp only [List.nil_append,prices] at ub ⊢
    induction post with
    | nil => simp only [total]; grind
    | cons d ds ih =>
      have first := ub d (.head _) 0 (.inl (later d (.head _)))
      have more := ih (fun a m => later a (.tail _ m)) (fun a m => ub a (.tail _ m))
      simp only [show ((0 : Nat) : Rat) = 0 from rfl,Rat.mul_zero,Rat.zero_mul,Rat.add_zero] at first
      simp only [total]
      grind
  | cons d ds ih =>
    change d.move.1 + time ds ≤ t at le
    rw [List.cons_append] at ub ⊢
    have first := ub d (.head _) 1 (.inr rfl)
    simp only [show ((1 : Nat) : Rat) = 1 from rfl,Rat.mul_one] at first
    have more := ih (t := t-d.move.1) (fun a m => ub a (.tail _ m)) (by grind)
    simp only [prices,total] at more ⊢
    grind

theorem integral (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (span : ∀ z, s.rep z = s.rep x) (paths : Anchored I A H anchors)
    (incl : ∀ z, A z = true → X z) (merged : Merged q H)
    (cut : Truncation J (enlarge A q X) B) (within : Prune.Sub (members xs) B)
    (p : Pending I A H fs xs v u) (on : OnTime A H q u)
    (alive : v ∈ xs) (avoid : ¬ S x) (cl : Clock fs q t) :
    cost I (real I H fs xs) + 2*chainPrice I rows S v +
      2*prices fs (unit H anchors) + 2*total (common X) (I.vertices.flatMap rows) ≤
      2*priceOn I rows (members xs) + 2*prices fs (weightOf (lost J)) + 3*t := by
  have k := sum (g := fun D => Path.count D (real I H fs xs)) (c := onChain S v)
    (a := unit H anchors) (j := surrounds X) (r := met (members xs)) (z := weightOf (lost J))
    cl (fun _ m _ ok => rate hist fixed span paths incl merged cut within p on alive avoid m ok)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [hist.price_length actual,price_chain l,common_total l,l.met_eq] at k
  exact k

theorem comparison (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (span : ∀ z, s.rep z = s.rep x) (paths : Anchored I A H anchors)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (dom : Domain A q H (vertices x y zs) C) (cut : Truncation J (enlarge A q (vertices x y zs)) B)
    (sub : Prune.Sub C B) (cl : Clock fs q t)
    (p : Pending I A H fs xs v u) (on : OnTime A H q u)
    (alloc : Allocation I T (vertices x y zs) rows μ err)
    (bl : T.block C) (safe : Safe T x)
    (trace : Blocks T (finish I H fs).graph C M)
    (pt : Point T (finish I H fs).graph (finish I H fs).graph M (members xs) S v) :
    2*cost I (real I H fs xs) + 4*prices fs (unit H anchors) ≤ 2*length I x y zs +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      2*prices fs (across x y) - 2*slack I.d (I.vertices.flatMap rows) x y zs +
      4*((I.vertices.length : Rat)*err) + 4*prices fs (weightOf (lost J)) + 6*t := by
  have dual := (l.comparison hist x y zs (List.nil_sublist _)).spec.1
  have deg := integral (X := vertices x y zs) hist l fixed span paths incl dom.merged cut
    ((pt.retained.trans trace.sub).trans sub) p on pt.live (safe pt.rule) cl
  have pay := local_payment alloc bl (fun _ m => dom.contains (.inl m))
    (.head _) safe trace pt
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  grind


end

end Restricted

end Orienteering.Growth.Completion
