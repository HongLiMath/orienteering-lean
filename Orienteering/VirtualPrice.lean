import Orienteering.VirtualIdle

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}

open Classical
noncomputable section
variable {anchors : List V} {d : Frame V} {k : Nat} {pre post : List (Frame V)}


def Deadline (A : V → Bool) (H : Pairs V) (fs : List (Frame V)) (u : V) (t : Rat) :=
  ∃ pre post, fs = pre ++ post ∧ time pre ≤ t ∧ ∀ d ∈ post, OnTime A H d.before u

theorem deadline (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (m : OnTime A H (sample I A lam t) u) :
    Deadline A H (run I A lam).periods u t := by
  obtain ⟨pre,post,q,split,_,eq,le,persist⟩ := sample_split I A nonneg pos
  obtain ⟨z,ok,a⟩ := m
  rw [← eq] at a
  exact ⟨pre,post,split,le,fun d md => ⟨z,ok,persist d md a⟩⟩

theorem Deadline.accumulate (early : Deadline A H fs u t) {g a b c : Region V → Rat}
    (ub : ∀ d ∈ fs, ∀ k : Nat, OnTime A H d.before u ∨ 1 ≤ k →
      period d.before d.move.1 g + 2*period d.before d.move.1 c + 2*period d.before d.move.1 a ≤
        2*period d.before d.move.1 b + (k : Rat)*d.move.1) :
    prices fs g + 2*prices fs c + 2*prices fs a ≤ 2*prices fs b + t := by
  obtain ⟨pre,post,rfl,le,later⟩ := early
  induction pre generalizing t with
  | nil =>
    change (0 : Rat) ≤ t at le
    simp only [List.nil_append] at ub ⊢
    have z := integrate_three (g := g) (a := a) (c := c) (b := b) post (fun d m => by
      simpa only [show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,Rat.add_zero] using ub d m 0 (.inl (later d m)))
    grind
  | cons d ds ih =>
    change d.move.1 + time ds ≤ t at le
    rw [List.cons_append] at ub ⊢
    have first := ub d (.head _) 1 (.inr (by decide))
    simp only [show ((1 : Nat) : Rat) = 1 from rfl,Rat.one_mul] at first
    have more := ih (t := t-d.move.1) (fun a m => ub a (.tail _ m)) (by grind)
    change period d.before d.move.1 g + prices (ds ++ post) g +
      2*(period d.before d.move.1 c + prices (ds ++ post) c) +
      2*(period d.before d.move.1 a + prices (ds ++ post) a) ≤
      2*(period d.before d.move.1 b + prices (ds ++ post) b) + t
    grind

theorem pending_cost (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : Pending I A H fs xs v u) (early : Deadline A H fs u t)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (alive : v ∈ xs) (S : Region V) :
    cost I (real I H fs xs) + 2*chainPrice I rows S v + 2*prices fs (unit H anchors) ≤
      2*priceOn I rows (members xs) + t := by
  have ub := early.accumulate (g := fun D => Path.count D (real I H fs xs))
    (a := unit H anchors) (c := onChain S v) (b := met (members xs))
    (fun _ m _ o => pending_rate hist p fixed span paths m o alive S)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [hist.price_length actual,price_chain l,l.met_eq] at ub
  exact ub

theorem pending_comparison (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : Pending I A H fs xs v u) (early : Deadline A H fs u t)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (y : V) (zs : List V)
    {μ err : Rat} (allocation : Allocation I T (vertices x y zs) rows μ err)
    (trace : Blocks T (finish I H fs).graph full M)
    (pt : Point T (finish I H fs).graph (finish I H fs).graph M (members xs) S v) :
    2*cost I (real I H fs xs) + 4*prices fs (unit H anchors) ≤ 2*length I x y zs +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      surcharge I rows fs x y zs + 4*((I.vertices.length : Rat)*err) + 2*t := by
  have dual := (l.comparison hist x y zs (List.nil_sublist _)).spec.1
  have deg := pending_cost hist l p early fixed span paths pt.live S
  have pay := payment pt allocation (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit)))
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  unfold surcharge
  grind


end

end Virtual

end Orienteering.Growth.Completion
