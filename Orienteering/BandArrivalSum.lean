import Orienteering.BandArrivalPins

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

omit [DecidableEq V] in
theorem met_mono (sub : X ⊆ Y) (D : Prune.Region V) :
    hits (members X) D → hits (members Y) D :=
  fun ⟨z,h,m⟩ => ⟨z,sub h,m⟩

theorem paid (hist : History J A l fs s) (ins : Insert J A F G u v) :
    opening J A fs (F,G) + costOn fs (pins J A F) ≤ costOn fs (pins J A G) := by
  unfold costOn opening
  rw [← Cuts.prices_add]
  apply Cuts.prices_le hist
  intro D
  have a := met_mono (pins_step ins) D
  have b := met_mono (inside hist F) D
  dsimp only
  unfold only met
  repeat' first | split | (solve | decide | grind)

theorem increase (hist : History J A l fs s) (sub : X ⊆ Y) :
    costOn fs X ≤ costOn fs Y := by
  apply Cuts.prices_le hist
  intro D
  have a := met_mono sub D
  unfold met
  repeat' first | split | (solve | decide | grind)

/-- Every item in the sequence can use a different pruned forest.
Only the sets forced by the insertions are nested. -/
theorem total_le (hist : History J A l fs s) (seq : Sequence J A H ps)
    (init : pins J A H ⊆ X) (cap : ∀ p ∈ ps, pins J A p.2 ⊆ X) :
    total (opening J A fs) ps + costOn fs (pins J A H) ≤ costOn fs X := by
  induction seq with
  | stop H =>
    rw [total,Rat.zero_add]
    exact increase hist init
  | @next F G u v ps ins tail ih =>
    have bound := ih (cap _ (.head _)) (fun p m => cap p (.tail _ m))
    have step := paid hist ins
    rw [total]
    grind

theorem price_change (hist : History J A l fs s) (seq : Sequence J A H ps)
    (cap : ∀ p ∈ ps, pins J A p.2 ⊆ pins J A H ++ Y) :
    total (opening J A fs) ps ≤ prices fs (only Y (pins J A H)) := by
  have le := total_le hist seq (fun {_} m => List.mem_append.mpr (.inl m)) cap
  have eq : met (members (pins J A H ++ Y)) =
      fun D => met (members (pins J A H)) D + only Y (pins J A H) D := by
    funext D
    have hits_eq : hits (members (pins J A H ++ Y)) D ↔
        hits (members (pins J A H)) D ∨ hits (members Y) D := by
      simp [hits,members,or_and_right,exists_or]
    unfold met only
    rw [hits_eq]
    repeat' first | split | (solve | decide | grind)
  unfold costOn at le
  rw [eq,Cuts.prices_add] at le
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
