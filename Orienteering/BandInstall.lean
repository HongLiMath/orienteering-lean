import Orienteering.BandPick

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V}
    {A : V → Bool} {W lam r : Rat} {L F : Gap.Slot V → Rat} {anchors : List V}
    {rows : V → List (Atom V)} {fs : List (Frame V)} {s : Growth.State V}
variable {zs : List V} {gs H : List (V × V)}

def plan (I : Instance V) (p : V → Rat) (x y : V) (zs : List V)
    (t : Rat) (gs H : List (V × V)) : Growth.Completion.Plan V :=
  let q := project I p x zs t
  ⟨H,gs.map (slot q x y t),legal q zs t,I.vertices.length,x,x,y,0,1⟩

structure Setup (I : Instance V) (p : V → Rat) (x y : V) (zs : List V)
    (t : Rat) (gs H : List (V × V)) (A : V → Bool) (W : Rat) : Prop where
  lip : ∀ u v, p v - p u ≤ I.d u v
  root : mask I p zs t x
  last : mask I p zs t y
  survive : ∀ z ∈ zs, mask I p zs t z
  fixed : A x
  pins : ∀ g ∈ gs, A g.1 ∧ A g.2
  ordered : Ordered (project I p x zs t) x y zs gs t
  outside : ∀ g ∈ gs, ∀ e ∈ H, ¬ Gap.usable (slot (project I p x zs t) x y t g) e
  pattern : Gap.Pattern (project I p x zs t) x y
    (gs.map (slot (project I p x zs t) x y t)) H W

theorem Setup.install (h : Setup I p x y zs t gs H A W) (nn : 0 ≤ t) :
    let J := common I p x zs t nn
    let b := plan I p x y zs t gs H
    Priced J A b t (W + adjustment b J (project I p x zs t)) (feeL x t) (feeR y t) := by
  intro J b
  apply price_from_potential h.fixed _ h.pattern (common_expand I p x nn zs)
    (fun _ ok => geometry nn h.lip h.root h.survive h.ordered h.outside ok)
  intro g m
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
  exact h.pins f hf

/-- The entire list for this multiplier. Neither a comparison walk
nor the name of a successful deletion is supplied. -/
def collectRules (J : Instance V) (A : V → Bool) (b : Growth.Completion.Plan V)
    (lam : Rat) :=
  let g := Growth.run J A lam
  (rules b.H g.periods).flatMap (candidates J b g.periods g.last)

theorem count_rules (J : Instance V) (pos : 0 ≤ lam) (fixed : A b.x) :
    (collectRules J A b lam).length ≤ 3*J.vertices.length*J.vertices.length := by
  have h := (record J A pos).1
  have span := Growth.connected J pos fixed
  let g := Growth.run J A lam
  have cap : (rules b.H g.periods).length ≤ 3*J.vertices.length :=
    Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (List.length_filterMap_le ..) (Growth.length_bound J A pos))
  exact Nat.le_trans (many_bound (rules b.H g.periods) (candidates J b g.periods g.last)
    (fun p _ => candidates_count (b:=b) h fixed span p)) (Nat.mul_le_mul_right _ cap)

def menu (I : Instance V) (p : V → Rat) (x y : V) (zs : List V)
    (t : Rat) (nn : 0 ≤ t) (gs H : List (V × V)) (A : V → Bool) (lam : Rat) :=
  let J := common I p x zs t nn
  let b := plan I p x y zs t gs H
  (collectRules J A b lam).map (List.map (retract x (mask I p zs t)))

theorem menu_bound (I : Instance V) (p : V → Rat) (x y : V) (zs : List V)
    (nn : 0 ≤ t) (gs H : List (V × V)) (fixed : A x) (pos : 0 ≤ lam) :
    (menu I p x y zs t nn gs H A lam).length ≤ 3*I.vertices.length*I.vertices.length := by
  have le := count_rules (common I p x zs t nn) (b:=plan I p x y zs t gs H) pos fixed
  rw [(common_profiles I p x nn zs).1] at le
  rw [menu,List.length_map]; exact le

end Orienteering.Discount.Carve.Band.Boundary
