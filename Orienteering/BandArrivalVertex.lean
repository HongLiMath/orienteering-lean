import Orienteering.BandArrivalFresh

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

variable {T : List V} {gs : List (Frame V)}

theorem marginal (J : Instance V) (U : List V) (miss : v ∉ K) :
    value J (v::U) - value J U ≤ value J (v::K) - value J K := by
  have a := modular J [v] U
  have b := modular J [v] K
  have c : value J (both [v] K) ≤ value J (both [v] U) := by
    apply value_mono
    intro z h
    obtain ⟨hz,mz⟩ := (mem_both [v] K z).mp h
    obtain rfl := List.mem_singleton.mp hz
    exact False.elim (miss mz)
  rw [List.cons_append,List.nil_append] at a b
  grind

theorem union_step (hist : History J A l fs s) (ins : Insert J A F W u v)
    (H : Pairs V) (miss : v ∉ Growth.Completion.keep J F fs) :
    let K := Growth.Completion.keep J F fs
    gain J fs H W - gain J fs H F ≤ value J (v::K)-value J K := by
  intro K
  let X := Growth.Completion.keep J H fs
  have sub : Rebate.seen J X W ≤ value J (v::Prefix.unionList F X) := by
    apply value_mono
    intro w h
    rcases (Prefix.union_mem W X w).mp h with left|right
    · exact .tail _ ((Prefix.union_mem F X w).mpr (.inl left))
    rcases (ins.pins w).mp (.inr right) with (a|b)|rfl
    · exact .tail _ ((Prefix.union_mem F X w).mpr (.inl ((pruned hist H).fixed a)))
    · exact .tail _ ((Prefix.union_mem F X w).mpr (.inr b))
    exact .head _
  have c := marginal J (Prefix.unionList F X) miss
  unfold Rebate.seen at sub
  unfold gain Rebate.seen
  dsimp only
  grind

theorem entire_gain (hist : History J A l fs s) (pos : 0 ≤ l) (ins : Insert J A F W u v)
    (H : Pairs V) (miss : v ∉ Growth.Completion.keep J F fs) :
    l*gain J fs H W ≤ prior J A fs H F +
      prices fs (only [v] (Growth.Completion.keep J F fs)) := by
  have step := Rat.mul_le_mul_of_nonneg_left (union_step hist ins H miss) pos
  have le : l*gain J fs H F ≤ prior J A fs H F := retained hist H F
  have extra := charge_vertex hist F v
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
