import Orienteering.BlockPort

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


def flowAt (ends : E → V × V) (es : List E) (w : E → Rat) (b : Block V) (out : Bool) :=
  total (fun e => w e * bit (b.mask (if out then (ends e).1 else (ends e).2))) es

def demand (qs : List (V × V)) (m : V → Bool) :=
  total (fun e => bit (m e.1) - bit (m e.2)) qs

structure Balance (ends : E → V × V) (es : List E) (top : List (Block V))
    (qs : List (V × V)) (w : E → Rat) : Prop where
  matchDemand : ∀ m, ConstantOn top m → flux ends es w m = demand qs m
  unit : ∀ b ∈ top, ∀ io, flowAt ends es w b io = 1

theorem flow_diff (ends : E → V × V) (es : List E) (w : E → Rat) (b : Block V) :
    flux ends es w b.mask = flowAt ends es w b true - flowAt ends es w b false := by
  unfold flux flowAt
  induction es <;> simp only [total,if_true,Bool.false_eq_true,if_false] <;> grind

theorem port_flux (I : Instance V) (ends : E → V × V) (es : List E) (w : E → Rat)
    {m : V → Bool} (ok : ConstantOn top m) :
    flux ends es w m = flux (wiring I top ends) es w (fun p => m p.1) := by
  apply congr_total
  intro e _
  simp only [wiring,tag_project I ok]

end Orienteering.Discount

namespace Orienteering.Discount
open DP Growth
variable {V E : Type} [DecidableEq V] {x : V} {es : List E} {w d : E → Rat}
  {I : Instance V} {ends : E → V × V} {top : List (Block V)} {b : Block V} {qs : List (V × V)}

theorem ordinary_net (I : Instance V) (ends : E → V × V) (es : List E) (w : E → Rat) (x : V) :
    net (wiring I top ends) es w (x,none) =
      flux ends es w (fun y => decide (y = x) && (owner top x).isNone) := by
  apply congr_total
  intro e _
  have eq (y : V) (io : Bool) : tag I top y io = (x,none) ↔
      (decide (y = x) && (owner top x).isNone) = true := by
    rw [tag_plain,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,owner_none]
  simp only [divergence,wiring,eq,bit]

theorem Flat.port_net (flat : Flat top) (I : Instance V) (m : b ∈ top) (mx : b.mask x)
    (ends : E → V × V) (es : List E) (w : E → Rat) (io : Bool) :
    net (wiring I top ends) es w (representative I b x,some io) =
      if io then flowAt ends es w b io else 0 - flowAt ends es w b io := by
  cases io <;> simp only [net,flowAt,if_true,Bool.false_eq_true,if_false]
  · induction es with
    | nil => simp only [total]; grind
    | cons e es ih =>
      rw [total,total]
      simp only [divergence,wiring,flat.tag_of I m mx,bit] at *
      grind
  apply congr_total
  intro e _
  simp only [divergence,wiring,flat.tag_of I m mx,bit]
  grind

theorem Balance.move (flat : Flat top) (h : Balance ends es top qs w)
    (eq : ∀ x, net (wiring I top ends) es d x = net (wiring I top ends) es w x) :
    Balance ends es top qs d := by
  constructor
  · intro m ok
    rw [← h.matchDemand m ok,port_flux I _ _ _ ok,port_flux I ends es w ok,flux_eq eq]
  intro b m io
  have ex : ∃ x, b.mask x := by
    apply Classical.byContradiction
    intro no
    have z : flowAt ends es w b io = 0 := by
      rw [← Prune.sum_zero es]
      apply congr_total
      intro e _
      have no' (x : V) : ¬ b.mask x := fun k => no ⟨_,k⟩
      simp [bit,no',Rat.mul_zero]
    rw [h.unit _ m] at z
    grind
  obtain ⟨x,mx⟩ := ex
  have q := eq (representative I b x,some io)
  rw [flat.port_net I m mx,flat.port_net I m mx,h.unit _ m] at q
  split at q <;> grind

end Orienteering.Discount
