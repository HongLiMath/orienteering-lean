import Orienteering.BandArrivalOrder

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
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {ps : List (Pairs V × Pairs V)}

theorem order_subset (J : Instance V) (pin : A u) (H : Pairs V) (front : List V) :
    ∀ p ∈ loop H u front, pins J A p.2 ⊆ pins J A H ++ front := by
  rintro ⟨F,G⟩ m z hz
  obtain ⟨i,v,mv,ins⟩ := inserted J pin m
  obtain ⟨pre,w,tail,eq,_,vis⟩ := Rebate.loop_detail J m
  have first : ∀ z ∈ pre, z ∈ front := fun z a => eq.symm ▸ List.mem_append.mpr (.inl a)
  have old : z ∈ pins J A H ↔ A z = true ∨ onPath H z := has ..
  have h := (ins.pins z).mp ((has J A G z).mp hz)
  have same := vis z
  rw [List.mem_append,old]
  grind

theorem scan (hist : History J A l fs s) (pin : A u) (H : Pairs V) (front : List V) :
    total (opening J A fs) (loop H u front) ≤ prices fs (only front (pins J A H)) :=
  price_change hist (loop_seq J pin H front) (order_subset J pin H front)

theorem credits (hist : History J A l fs s) (X Y K : List V) :
    prices fs (only X Y) + costOn fs (both K Y) ≤ costOn fs (X++K) := by
  unfold costOn
  rw [← Cuts.prices_add]
  apply Cuts.prices_le hist
  intro D
  have a : hits (members (both K Y)) D → hits (members Y) D :=
    met_mono (fun {w} h => ((mem_both K Y w).mp h).2) D
  have b : hits (members (both K Y)) D → hits (members (X++K)) D :=
    met_mono (fun {w} h => List.mem_append.mpr (.inr ((mem_both K Y w).mp h).1)) D
  have c : hits (members X) D → hits (members (X++K)) D :=
    met_mono (fun {_} h => List.mem_append.mpr (.inl h)) D
  unfold met only
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
