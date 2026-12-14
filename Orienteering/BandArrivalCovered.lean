import Orienteering.BandArrivalWalk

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

def covered (J : Instance V) (fs : List (Frame V)) (K : List V) (z : V) :=
  z ∈ K ∨ ∃ x ∈ K, ∃ y ∈ K, (graph fs).edge x y ∧ J.d x z + J.d z y ≤ J.d x y

theorem covered_cost (hist : History J A l fs s) (inK : ∀ z ∈ Y, covered J fs K z) :
    costOn fs (Y++K) ≤ costOn fs K := by
  induction Y with
  | nil => exact Rat.le_refl
  | cons z Y ih =>
    apply Rat.le_trans _ (ih (fun w a => inK w (.tail _ a)))
    rcases inK z (.head _) with m | ⟨i,h,j,k,e,le⟩
    · apply increase hist
      intro w mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact List.mem_append.mpr (.inr m)
      exact h
    exact tight hist e le (List.mem_append.mpr (.inr h)) (List.mem_append.mpr (.inr k))

theorem correct {allow : V × V → Bool}
    (all : ∀ e, allow e = true) (hist : History J A l fs s)
    (pr : Pruned hist G K) :
    ∀ e ∈ Gap.corrected J allow J.vertices.length G (real J G fs K) [],
      covered J fs K e.1 ∧ covered J fs K e.2 := by
  intro e m
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp h with h|h
    · exact ⟨.inl (pr.used ⟨_,h,.inl rfl⟩),.inl (pr.used ⟨_,h,.inr rfl⟩)⟩
    have z := real_edges e h
    exact ⟨.inl z.1,.inl z.2.1⟩
  obtain ⟨f,mf,he⟩ := List.mem_flatMap.mp h
  have z := real_edges f mf
  have ok : Gap.Realizable J allow J.vertices.length f :=
    ⟨[f],.cons (.nil _), List.length_pos_of_mem (J.complete f.1),fun _ _ => all _,
      by rw [total,total,Rat.add_zero]; exact Rat.le_refl⟩
  have path : Trail f.1 f.2 (Gap.routeEdge J allow J.vertices.length f) := (solve_spec ..).1
  have pays := (Gap.route_ok ok).2
  have both (v : V) (m : v = e.1 ∨ v = e.2) : covered J fs K v :=
    .inr ⟨_,z.1,_,z.2.1,z.2.2,Rat.le_trans ((trail_bound J path).2 e he v m) pays⟩
  exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
