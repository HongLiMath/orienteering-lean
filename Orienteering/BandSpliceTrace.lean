import Orienteering.BandSplicePay

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

/-- All data in an insertion are read from the two arc lists.
Protection retains the old survivors as well as the new vertex. -/
theorem promoted_union (pos : 0 ≤ lam) (fixed : A x) (p : Insert J A H H' u v) :
    let fs := (Growth.run J A lam).periods
    v :: Growth.Completion.keep J H fs ⊆ promoted J H H' fs := by
  intro fs
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  have pr := pruned hist H
  have a := (promoted_spec hist H H').1
  have safe : Safe (guarded hist.hierarchy H') x := fun _ d => hist.safe fixed d.1
  have cover := a.preserve (fun _ _ => trivial) (pr.fixed fixed) safe
    (pr.connected span) (fun _ d => pr.stable ((p.rule_iff hist _).mp d).1)
      (fun _ _ _ _ m => m)
  intro w m
  rcases List.mem_cons.mp m with rfl|m
  · exact a.root (fun _ d => ((p.rule_iff hist _).mp d).2) trivial
  exact cover m

variable {pairs : List (Pairs V × Pairs V)} {F G : Pairs V}

/-- The invariant is only about the actual arc lists. In particular
it does not require choosing a comparison walk or a quota. -/
inductive Sequence (J : Instance V) (A : V → Bool) :
    Pairs V → List (Pairs V × Pairs V) → Prop
  | stop (H) : Sequence J A H []
  | next {H G u v ps} : Insert J A H G u v → Sequence J A G ps →
      Sequence J A H ((H,G)::ps)

theorem edits_seq (J : Instance V) (A : V → Bool) (es ds : Pairs V) (u z : V) (vs : List V) :
    Sequence J A (es ++ (u,z)::ds) (edits ds z es u vs) := by
  induction vs generalizing es u with
  | nil => exact .stop _
  | cons v vs ih =>
    rw [edits]
    refine .next (splice J A es ds u v z) ?_
    have h := ih (es ++ [(u,v)]) v
    rw [List.append_assoc,List.cons_append,List.nil_append] at h
    exact h

theorem loop_seq (J : Instance V) (base : A u) (H : Pairs V) (vs : List V) :
    Sequence J A H (loop H u vs) := by
  cases vs with
  | nil => exact .stop _
  | cons v vs =>
    exact .next (extend_insert J (.inl base) v) (edits_seq J A (H ++ [(u,v)]) [] u v vs)

def crosses (J : Instance V) (fs : List (Frame V)) (r : Rat) (p : Pairs V × Pairs V) :=
  value J (Growth.Completion.keep J p.1 fs) < r ∧ r ≤ value J (promoted J p.1 p.2 fs)

theorem Sequence.jump (seq : Sequence J A H pairs)
    (hist : History J A lam fs s) (fixed : A x) (span : ∀ w, s.rep w = s.rep x)
    (low : value J (Growth.Completion.keep J H fs) < r)
    (m : (F,G) ∈ pairs) (high : r ≤ value J (promoted J F G fs)) :
    ∃ p ∈ pairs, crosses J fs r p := by
  induction seq with
  | stop => contradiction
  | @next H H' i j ps move tail ih =>
    by_cases high' : r ≤ value J (promoted J H H' fs)
    · exact ⟨_,.head _,low,high'⟩
    have le := move.upper hist fixed span
    have lt : value J (Growth.Completion.keep J H' fs) < r := by grind
    rcases List.mem_cons.mp m with same|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      contradiction
    obtain ⟨p,m,c⟩ := ih lt rest
    exact ⟨p,.tail _ m,c⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
