import Orienteering.BandPrefixRight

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

def without (J : Instance V) (U : List V) (v : V) :=
  value J (U.filter fun w => decide (w ≠ v))

theorem without_mono (J : Instance V) (v : V) (inc : xs ⊆ ys) :
    without J xs v ≤ without J ys v := by
  apply value_mono
  intro w m
  obtain ⟨p,q⟩ := List.mem_filter.mp m
  exact List.mem_filter.mpr ⟨inc p,q⟩

theorem at_first (J : Instance V) (fixed : A x) (y : V) (pos : 0 ≤ l)
    (H : Pairs V) (v : V) (missing : v ∉ Growth.Completion.keep J H (Growth.run J A l).periods) :
    let fs := (Growth.run J A l).periods
    let U := promoted J H (extend H x v) fs
    ∃ d ∈ views J x y A l H (extend H x v),
      d.2 = v ∧ (v :: Growth.Completion.keep J H fs) ⊆ d.1 ∧ lower J d ≤ without J U v := by
  intro fs U
  have step := extend_insert (H:=H) J (.inl fixed) v
  have union := promoted_union pos fixed step
  obtain ⟨d,md,mem,sub,all,no⟩ := targeted step fixed y pos union
    (fun inc => missing (inc (.head _)))
  have eq := (List.mem_cons.mp mem).resolve_right no
  exact ⟨d,md,eq,sub,by rw [lower,eq]; exact without_mono J v all⟩

def firstFee (I J : Instance V) (x y v : V) (l : Rat) (U : List V) :=
  4*l*(without J U v - reward I x y []) + 2*min (J.d x v) (J.d y v)

theorem first_le (I J : Instance V) (x y : V) (pos : 0 ≤ l)
    {d : List V × V} (eq : d.2 = v) (le : lower J d ≤ without J zs v) :
    leafFee I J x y x l [v] d ≤ firstFee I J x y v l zs := by
  have mul := Rat.mul_le_mul_of_nonneg_left (show lower J d-reward I x y [] ≤
    without J zs v-reward I x y [] by grind) pos
  have zero : prior J x [v] = 0 := rfl
  rw [leafFee,nearLeaf,eq,zero,firstFee]
  grind

/-- Charging the deletion of the inserted vertex itself avoids paying
for any part of its reward, however large. -/
theorem first_gain (I : Instance V) (a x y : V) (R : Rat) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∀ v rest, order J x y B H G r = v::rest →
    v ∉ Growth.Completion.keep J H fs →
    firstFee I J x y v l (promoted J H (extend H x v) fs) ≤ allowance I a x y R →
    value J (v::Growth.Completion.keep J H fs) ≤ ceiling I a R x y := by
  intro M J ds B m l r pair H G fs v rest eq miss ok
  have pos := nonneg_rates J B x (ends pair).1
  have fixed : B x := mark_start ..
  obtain ⟨d,md,id,cover,le⟩ := at_first J fixed y pos H v miss
  have row := view_mem I R x y l r pair x fixed [v] rest eq (H,extend H x v) (.head _) d md
  exact Rat.le_trans (value_mono J (fun _ m => cover m))
    (ceiling_ge row (Rat.le_trans (first_le I J x y pos id le) ok))

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
