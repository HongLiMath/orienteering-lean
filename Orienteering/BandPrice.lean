import Orienteering.BandGeometry

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V} {A : V → Bool} {W : Rat}
    {L F : Gap.Slot V → Rat}

/-- Gap repair works with any admissible potential. The offer stores
its cost relative to the plan's origin. Translating the bound by the
difference of the two endpoint increments makes the two conventions agree. -/
def adjustment (b : Growth.Completion.Plan V) (J : Instance V) (q : V → Rat) :=
  J.d b.a b.y - J.d b.a b.x - (q b.y - q b.x)

theorem price_from_potential (start : A b.x)
    (pins : ∀ g ∈ b.gaps, A g.l ∧ A g.r)
    (layout : Gap.Pattern p b.x b.y b.gaps b.H W)
    (realize : ∀ e, Gap.Realizable J b.allowed b.n e)
    (geo : ∀ ds, (∀ e ∈ ds, b.allowed e) → Gap.Geometry J b.H ds p t L F b.gaps) :
    Priced J A b t (W + adjustment b J p) L F := by
  refine ⟨start,?_⟩
  intro xs ds G incl span
  obtain ⟨sub,le⟩ := Gap.gaps span (incl start)
    (fun g m => ⟨incl (pins g m).1,incl (pins g m).2⟩)
    layout (fun e _ => realize e) geo
  obtain ⟨eq,shorter⟩ := b.usual J xs ds (value_mono _ (fun _ m => sub m))
  constructor
  · simp only [Growth.Completion.Plan.offer,if_pos eq]
    exact Strip.same_value J xs
  change length J b.x b.y (b.choose J xs ds) + J.d b.a b.x - J.d b.a b.y ≤ _
  change length J b.x b.y (b.path J ds) + _ ≤
    2*Growth.cost J ds + total (metric J) b.H + W + total L b.gaps + total F b.gaps at le
  unfold Growth.Completion.Plan.change adjustment
  grind

/-- Undoing the offer's cost convention consumes the adjustment exactly. -/
theorem actual_price (suit : Priced J A b t (W + adjustment b J p) L F)
    (pins : ∀ ⦃v⦄, A v = true → v ∈ xs) {G : Prune.Graph V}
    (span : Gap.Spans G xs (b.H ++ es)) :
    (b.offer J xs es).credit = rewardSet J (members xs) ∧
    length J b.x b.y (b.choose J xs es) + (p b.y - p b.x) ≤
      2*Growth.cost J es + b.change J W L F := by
  obtain ⟨credit,le⟩ := suit.price pins span
  refine ⟨credit,?_⟩
  change length J b.x b.y (b.choose J xs es) + J.d b.a b.x - J.d b.a b.y ≤ _ at le
  unfold Growth.Completion.Plan.change adjustment at le
  unfold Growth.Completion.Plan.change
  grind

end Orienteering.Discount.Carve.Band.Boundary
