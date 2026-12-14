import Orienteering.Layout

namespace Orienteering.DP
variable {V : Type} (I : Instance V) [DecidableEq V]

/-- What the earlier sections still have to supply for a comparison
path. The increasing case needs an unrounded run. The general case
requires only the local menu bounds and compatible records. -/
inductive Witness (a b : V) (o : List V) (g : Graph V) : Prop where
  | increasing (n : Nat) (h : Rat) (p : Entry V)
      (scale : Scale g n (excess I a b o) h)
      (lower : h ≤ excess I a b o)
      (path : Run g g.edges p) (dest : p.node = g.sink)
      (count : p.steps ≤ n) (gain : reward I a b o ≤ p.credit)
      (cost : p.cost ≤ excess I a b o)
  | general (n : Nat) (h bound : Rat) (s : Stage V) (ss : List (Stage V))
      (scale : Scale g n (excess I a b o) h)
      (margin : Margin h bound (excess I a b o))
      (initial : s.price = 0)
      (chain : Chain (reward I a b o) (lo s.slots) (s :: ss))
      (prices : ∀ v ∈ s :: ss, Priced (reward I a b o) bound v)
      (init : 0 ≤ g.initial)
      (joins : ∀ v ∈ s :: ss, Layout 0 g.sink g.edges v.slots ∧ v.slots.length ≤ 2 * n)

theorem list_of_witness {a b : V} {g : Graph V} {o : List V}
    (hs : Sound I a b g) (h : Witness I a b o g) :
    ∃ w ∈ listed a b g, reward I a b o ≤ reward I a b w ∧
      excess I a b w ≤ 2 * excess I a b o := by
  cases h with
  | increasing n h p scale lower path dest count gain hc =>
    refine transfer I hs o p path dest gain ?_ scale.fits
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count) hs.scale
    have h0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hs.scale
    have hu := scale.unit_eq
    have hn : 128 * ((n : Rat) * g.unit) = h := by rw [← Rat.mul_assoc]; exact hu
    grind
  | general n h bound s ss scale hm initial chain prices init joins =>
    obtain ⟨v,hv,es,sel,weight,cost'⟩ := combine s ss initial chain prices
    obtain ⟨layout, size⟩ := joins v hv
    obtain ⟨p,run,dest,count,hgain,hcost⟩ :=
      embeds_of_layout (s := v) layout size init es sel
    refine transfer I hs o p run dest (Rat.le_trans weight hgain) ?_ scale.fits
    have budget := margin_pays hs.scale scale hm count
    have := Rat.le_trans hcost cost'
    grind

end Orienteering.DP
