import Orienteering.PivotContactCost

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
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
variable {d : List V × V}

theorem touched_visits (mv : Insert J A F G u v) (par : Euler.Parity x y F)
    (paths : Anchored J A F anchors) (tree : Pivot.Links J A F anchors φ c) (fixed : A x)
    (incl : ∀ z, A z = true → z ∈ route x y xs) (pos : 0 ≤ l)
    (lg : Ledger J A l (Growth.run J A l).periods (Growth.run J A l).last rows)
    (mem : d ∈ views J x y A l F G) :
    let fs := (Growth.run J A l).periods
    ∃ w ∈ step J x y A l F G, d.1 ⊆ route x y w ∧
      length J x y w + 4*prices fs (met (members anchors)) ≤ 2*length J x y xs + 4*l*(lower J d - reward J x y xs) +
        surcharge J rows fs x y xs + charge J fs anchors F + 2*Pivot.Contact.loss (Growth.Completion.keep J F fs) fs d.2 + 2*c := by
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
  obtain ⟨_,le⟩ := actual_price (J:=J) (b:=b) (p:=J.d x) use mid.pins conn
  refine ⟨b.choose J d.1 (real J F fs d.1),List.mem_map.mpr ⟨d,mem,rfl⟩,?_,?_⟩
  · exact Prefix.chosen_visits J par fixed mid.pins conn
  have prior := pruned hist F
  have bill := Pivot.Contact.linked_comparison hist lg mid span paths tree fixed
    (fun _ f => prior.cuts.cover trivial f) (exposure ord.trace m).2.2 y xs alloc cut pt
  rw [lower_eq]
  change length J x y (b.choose J d.1 (real J F fs d.1)) + (J.d x y-J.d x x) ≤
    2*Growth.cost J (real J F fs d.1) + (plan J (J.d x) x y [] 0 [] F).change J
      (J.d x y-J.d x x) (feeL x 0) (feeR y 0) at le
  rw [Whole.change] at le
  simp only [Rat.mul_zero,Rat.add_zero] at bill
  unfold charge
  dsimp only [fs] at le ⊢
  grind



end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
