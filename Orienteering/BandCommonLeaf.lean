import Orienteering.VirtualLeafPrice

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

omit [DecidableEq V] in
theorem contained {P : Prune.Region V → V → Prop} {U Z : Prune.Region V}
    {ls : List (Prune.Region V × V)} (h : Prune.Trace P U Z ls) :
    ∀ w, Z w → U w := by
  induction h with
  | stop => exact fun _ h => h
  | del _ _ _ k => exact fun w h => (k w h).1

omit [DecidableEq V] in
theorem exposure {P : Prune.Region V → V → Prop} {U Z : Prune.Region V}
    {ls : List (Prune.Region V × V)} (h : Prune.Trace P U Z ls)
    {j : Prune.Region V × V} (m : j ∈ ls) :
    U j.2 ∧ ¬ Z j.2 ∧ Prune.Sub Z (rest j.1 (one j.2)) := by
  induction h with
  | stop => contradiction
  | @del U Z v xs live step rem ih =>
    rcases List.mem_cons.mp m with rfl | later
    · exact ⟨live,fun t => (contained rem v t).2 rfl,fun _ t => contained rem _ t⟩
    exact ⟨(ih later).1.1,(ih later).2⟩

theorem all_views (move : Insert J A F G u v) (fixed : A x) (y : V) (pos : 0 ≤ l)
    {d : List V × V} (md : d ∈ views J x y A l F G) :
    let fs := (Growth.run J A l).periods
    d.2 ∈ promoted J F G fs ∧ d.2 ∉ Growth.Completion.keep J F fs ∧
      value J (Growth.Completion.keep J F fs) ≤ lower J d ∧
      ∀ z, A z → prices fs (across z d.2) ≤ 2*prices fs (across z v) := by
  intro fs
  have hist := (record J A pos).1
  have ord := (move.promote hist fixed (Growth.connected J pos fixed)).2
  have m := List.mem_map_of_mem (f:=fun z : List V × V => (members z.1,z.2)) md
  unfold views upViews at m
  dsimp only at m
  rw [Wood.views_eq] at m
  obtain ⟨alive,gone,inc⟩ := exposure ord.trace m
  refine ⟨alive,gone,?_,fun z mark => move.leaf_price hist mark
    (Growth.connected J pos mark) alive gone⟩
  apply value_mono
  intro w h
  exact List.mem_filter.mpr ⟨(inc h).1,decide_eq_true (inc h).2⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
