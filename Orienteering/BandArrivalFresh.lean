import Orienteering.BandArrivalDistance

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

/-- A useful promotion must protect a genuinely new vertex. If the
vertex survived already, its entire old pruning order remains legal. -/
theorem fresh_step (pos : 0 ≤ l) (fixed : A x) (ins : Insert J A F W u v)
    {b : List V × V} (mem : b ∈ views J x y A l F W) :
    v ∉ Growth.Completion.keep J F (Growth.run J A l).periods := by
  intro old
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  have pr := pruned hist F
  have earlier := Virtual.retain pr.cuts old
  have safe : Safe (protect (guarded hist.hierarchy F) v) v := fun _ r => r.2
  have tr := (ins.promote hist fixed span).1
  have more := promoted_union pos fixed ins
  have inside := earlier.preserve (fun _ _ => trivial) (more (.head _)) safe
    (tr.connected (tree hist F span).spanning)
    (fun _ h => (promoted_spec hist F W).2 ((ins.rule_iff hist _).mpr h))
    (fun _ _ _ _ m => m)
  obtain ⟨a,b,_⟩ := all_views ins fixed y pos mem
  exact b (inside a)

theorem charge_vertex (hist : History J A l fs s) (F : Pairs V) (v : V) :
    let K := Growth.Completion.keep J F fs
    l*(value J (v::K)-value J K) ≤ prices fs (only [v] K) := by
  intro K
  have pr := pruned hist F
  have le := Rebate.reward_growth (ys:=v::K) hist pr (fun z h => .tail _ (pr.fixed h))
  have eq : met (members (v::K)) = fun D => only [v] K D + met (members K) D := by
    funext D
    have h : hits (members (v::K)) D ↔ hits (members [v]) D ∨ hits (members K) D := by
      simp [hits,members,or_and_right,exists_or]
    unfold met only
    rw [h]
    repeat' first | split | (solve | decide | grind)
  rw [eq,Cuts.prices_add] at le
  exact Rat.le_trans le ((show ∀ a b : Rat, a+b-b ≤ a by intros; grind) _ _)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
