import Orienteering.PivotPayment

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

variable {φ : Prune.Region V → Rat} {F G : Pairs V}

omit [DecidableEq V] in
theorem edit_prefix (es ds : Pairs V) (u z : V)
    (m : (F,G) ∈ edits ds z es u vs) : ∃ gs, F = es ++ gs := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons v vs ih =>
    rw [edits,List.mem_cons] at m
    rcases m with a|a
    · exact ⟨_,(Prod.mk.inj a).1⟩
    obtain ⟨gs,eq⟩ := ih _ _ a
    exact ⟨_,eq.trans (List.append_assoc ..)⟩

theorem loop_links (tree : Pivot.Links J A H anchors φ c)
    (m : (F,G) ∈ loop H u vs) : Pivot.Links J A F anchors φ c := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [loop,List.mem_cons] at m
    rcases m with a|a
    · rw [(Prod.mk.inj a).1]; exact tree
    obtain ⟨gs,eq⟩ := edit_prefix _ _ _ _ a
    rw [eq,List.append_assoc]
    apply tree.extend
    intro i j h
    rw [seed,Wood.scan_append]
    exact Wood.scan_unites J _ h

variable {d : List V × V}

theorem linked_view (mv : Insert J A F G u v) (par : Euler.Parity x y F)
    (paths : Anchored J A F anchors) (tree : Pivot.Links J A F anchors φ c) (fixed : A x)
    (incl : ∀ z, A z = true → z ∈ route x y xs) (pos : 0 ≤ l)
    (lg : Ledger J A l (Growth.run J A l).periods (Growth.run J A l).last rows)
    (mem : d ∈ views J x y A l F G) :
    let fs := (Growth.run J A l).periods
    ∃ w ∈ step J x y A l F G, value J d.1 ≤ reward J x y w ∧
      ∀ z, A z → length J x y w + 4*prices fs (met (members anchors)) ≤ 2*length J x y xs + 4*l*(lower J d - reward J x y xs) +
        surcharge J rows fs x y xs + charge J fs anchors F + 2*prices fs (across z d.2) + 2*c := by
  intro fs
  let b := plan J (J.d x) x y [] 0 [] F
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  obtain ⟨cut,ord⟩ := mv.promote hist fixed span
  have m := List.mem_map_of_mem (f:=fun z : List V × V => (members z.1,z.2)) mem
  unfold views upViews at m
  dsimp only at m
  rw [Wood.views_eq] at m
  obtain ⟨mid,S,pt⟩ := Growth.Completion.during hist F span cut ord m
  have alloc := guarded_allocation _ F (lg.allocation hist (X:=vertices x y xs) incl)
  have conn : Gap.Spans (finish J F fs).graph d.1 (F ++ real J F fs d.1) :=
    ⟨mid.pres _ (Growth.Completion.tree hist F span).spanning,fun _ a _ c e => Window.all_edges a c e⟩
  have use := (build J par fixed).install Rat.le_refl
  obtain ⟨re,le⟩ := actual_price (J:=J) (b:=b) (p:=J.d x) use mid.pins conn
  refine ⟨b.choose J d.1 (real J F fs d.1),List.mem_map.mpr ⟨d,mem,rfl⟩,?_,?_⟩
  · unfold members at re
    rw [Strip.same_value,← re]
    exact b.valid J _ _
  intro z pin
  have away : ¬ S z := hist.safe pin pt.rule.1
  have bill := Pivot.linked_comparison hist lg mid span paths tree pin away y xs alloc cut pt
  rw [lower_eq]
  change length J x y (b.choose J d.1 (real J F fs d.1)) + (J.d x y-J.d x x) ≤
    2*Growth.cost J (real J F fs d.1) + (plan J (J.d x) x y [] 0 [] F).change J
      (J.d x y-J.d x x) (feeL x 0) (feeR y 0) at le
  rw [Whole.change] at le
  simp only [Rat.mul_zero,Rat.add_zero] at bill
  unfold charge
  dsimp only [fs] at le ⊢
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
