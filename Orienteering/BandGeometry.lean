import Orienteering.BandSides

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V} {gs H : List (V × V)}

/-- The hypotheses refer only to the input, guessed endpoints and
the virtual edges. No test depends on the forest to be expanded. -/
structure Ordered (q : V → Rat) (x y : V) (zs : List V) (gs : List (V × V)) (t : Rat) : Prop where
  low : ∀ g ∈ gs, g.1 ≠ x → g.1 ∈ zs
  high : ∀ g ∈ gs, g.2 ≠ y → g.2 ∈ zs
  within : ∀ g ∈ gs, q g.1 ≤ q g.2 ∨
    ((g.1 = x ∨ g.2 = y) ∧ q g.1 ≤ q g.2 + t) ∨ (g.1 = x ∧ g.2 = y)
  apart : gs.Pairwise (fun g k => g.2 ≠ y ∧ k.1 ≠ x ∧ g.2 ∈ zs ∧ k.1 ∈ zs ∧ q g.2 ≤ q k.1)

variable [DecidableEq V]

theorem geometry (nn : 0 ≤ t) (lip : ∀ u v, p v - p u ≤ I.d u v)
    (root : mask I p zs t x) (kept : ∀ z ∈ zs, mask I p zs t z)
    (ord : Ordered (project I p x zs t) x y zs gs t)
    (free : ∀ g ∈ gs, ∀ e ∈ H, ¬ Gap.usable (slot (project I p x zs t) x y t g) e)
    (ok : ∀ e ∈ es, legal (project I p x zs t) zs t e) :
    let q := project I p x zs t
    Gap.Geometry (common I p x zs t nn) H es q t (feeL x t) (feeR y t)
      (gs.map (slot q x y t)) := by
  intro q
  have bands (z : V) (m : z ∈ zs) := sides nn root (kept z m) m ok
  refine ⟨nn,project_lip nn lip,?_,?_,?_,?_,?_⟩
  · intro g m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    intro v l r
    change q b.1 - 5*t ≤ q v ∧ q v ≤ q b.2 + 5*t
    have w : q b.1 ≤ q b.2 ∨ ((b.1 = x ∨ b.2 = y) ∧
        q b.1 ≤ q b.2 + t) ∨ (b.1 = x ∧ b.2 = y) := ord.within b h
    change (slot q x y t b).low v = true at l
    change (slot q x y t b).high v = true at r
    by_cases lo : b.1 = x <;> by_cases hi : b.2 = y <;>
      simp only [slot,lo,hi,if_true,if_false,left,decide_eq_true_eq] at l r <;> grind
  · intro g m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    by_cases eq : b.1 = x
    · exact .inl ⟨by simp [slot,eq],by simp [feeL,slot,eq]⟩
    refine .inr ⟨?_,by simp [feeL,slot,eq]⟩
    simpa only [slot,if_neg eq] using (bands b.1 (ord.low b h eq)).1
  · intro g m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    by_cases eq : b.2 = y
    · exact .inl ⟨by simp [slot,eq],by simp [feeR,slot,eq]⟩
    refine .inr ⟨?_,by simp [feeR,slot,eq]⟩
    simpa only [slot,if_neg eq] using (bands b.2 (ord.high b h eq)).2
  · intro g m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    exact free b h
  apply List.pairwise_map.mpr
  apply ord.apart.imp
  intro g k data
  obtain ⟨ne₁,ne₂,m₁,m₂,le⟩ := data
  refine ⟨?_,?_,le⟩
  · simpa only [slot,if_neg ne₁] using (bands g.2 m₁).2
  simpa only [slot,if_neg ne₂] using (bands k.1 m₂).1

end Orienteering.Discount.Carve.Band.Boundary
