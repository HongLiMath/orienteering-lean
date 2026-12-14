import Orienteering.BandArrivalPrice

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

def pins (J : Instance V) (A : V → Bool) (F : Pairs V) :=
  J.vertices.filter fun w => decide (A w = true ∨ onPath F w)

omit [DecidableEq V] in
theorem has (J : Instance V) (A : V → Bool) (F : Pairs V) (w : V) :
    w ∈ pins J A F ↔ A w = true ∨ onPath F w := by
  simp [pins,J.complete w]

theorem inside (hist : History J A l fs s) (F : Pairs V) :
    pins J A F ⊆ Growth.Completion.keep J F fs :=
  fun w m => ((has J A F w).mp m).elim (pruned hist F).fixed (pruned hist F).used

def opening (J : Instance V) (A : V → Bool) (fs : List (Frame V)) (p : Pairs V × Pairs V) :=
  prices fs (only (pins J A p.2) (Growth.Completion.keep J p.1 fs))

theorem first (hist : History J A l fs s) (ins : Insert J A F G u v) :
    let K := Growth.Completion.keep J F fs
    delay K fs v = idleTime K fs v + opening J A fs (F,G) := by
  intro K
  rw [delay_split hist]
  have pins_eq (z : V) : z ∈ pins J A G ↔ z ∈ pins J A F ∨ z = v := by
    rw [has,has,ins.pins]
  have eq : only [v] K = only (pins J A G) K := by
    funext D
    have hit : hits (members (pins J A G)) D ↔
        hits (members (pins J A F)) D ∨ hits (members [v]) D := by
      simp [hits,members,pins_eq,or_and_right,exists_or]
    have sub : hits (members (pins J A F)) D → hits (members K) D :=
      fun ⟨z,h,m⟩ => ⟨z,inside hist F h,m⟩
    unfold only
    rw [hit]
    grind
  rw [eq]
  rfl

theorem pins_step (ins : Insert J A F G u v) :
    pins J A F ⊆ pins J A G := by
  intro z m
  rw [has,ins.pins]
  exact .inl ((has J A F z).mp m)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
