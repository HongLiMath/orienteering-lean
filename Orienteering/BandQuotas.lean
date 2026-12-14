import Orienteering.BandInstall

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V}
    {A : V → Bool} {W lam r : Rat} {L F : Gap.Slot V → Rat} {anchors : List V}
    {rows : V → List (Atom V)} {fs : List (Frame V)} {s : Growth.State V}
variable {zs : List V} {gs H : List (V × V)}

theorem Setup.quota (d : Setup I p x y zs t gs H A W) (nn : 0 ≤ t)
    (pos : 0 ≤ lam) (paths : Anchored (common I p x zs t nn) A H anchors)
    (incl : ∀ z, A z = true → z ∈ route x y xs) :
    let J := common I p x zs t nn
    let g := Growth.run J A lam
    let b := plan I p x y zs t gs H
    ∃ rows, Ledger J A lam g.periods g.last rows ∧
    ∀ rule ∈ rules H g.periods, ∀ r, value J (Growth.Completion.keep J H g.periods) < r →
      r ≤ value J (larger J H g.periods rule) →
      ∃ w ∈ menu I p x y zs t nn gs H A lam, r ≤ reward I x y w ∧
        length I x y w + (p y - p x) ≤
          2*length J x y xs + 4*lam*(r - reward J x y xs) +
          surcharge J rows g.periods x y xs + b.change J W (feeL x t) (feeR y t) -
          4*prices g.periods (unit H anchors) := by
  intro J g b
  have hist := (record J A pos).1
  obtain ⟨rows,l⟩ := hist.ledger
  refine ⟨rows,l,?_⟩
  intro rule m r lo hi
  have use := d.install nn
  have span := Growth.connected J pos d.fixed
  obtain ⟨w,mw,re,le⟩ := pick (b:=b) (xs:=xs) pos hist use span l paths incl rule lo hi
  obtain ⟨ld,rd⟩ := return_common nn d.last x w
  refine ⟨_,List.mem_map.mpr ⟨w,List.mem_flatMap.mpr ⟨rule,m,mw⟩,rfl⟩,
    Rat.le_trans re rd,?_⟩
  have endpoints : project I p x zs t b.y - project I p x zs t b.x = p y - p x := by
    change project I p x zs t y - project I p x zs t x = _
    unfold project
    rw [Boundary.fixed d.last,retract_first]
  rw [endpoints] at le
  exact Rat.le_trans (Rat.add_le_add_right.mpr ld) le

/-- In the comparison argument the same table works for every quota
and every deletion. The upper bound now uses the original comparison
length and reward, with no extra term for changing coordinates. -/
theorem interpolate_original (d : Setup I (I.d a) x y zs t gs H A W)
    (h : Contacts I a R t zs (route x y xs)) (nn : 0 ≤ t)
    (pos : 0 ≤ lam) (paths : Anchored (common I (I.d a) x zs t nn) A H anchors)
    (incl : ∀ z, A z = true → z ∈ route x y xs) :
    let J := common I (I.d a) x zs t nn
    let g := Growth.run J A lam
    let b := plan I (I.d a) x y zs t gs H
    let ws := menu I (I.d a) x y zs t nn gs H A lam
    ws.length ≤ 3*I.vertices.length*I.vertices.length ∧
    ∃ rows, Ledger J A lam g.periods g.last rows ∧
    ∀ rule ∈ rules H g.periods, ∀ r, value J (Growth.Completion.keep J H g.periods) < r →
      r ≤ value J (larger J H g.periods rule) →
      ∃ w ∈ ws, r ≤ reward I x y w ∧
        length I x y w + (I.d a y - I.d a x) ≤
          2*length I x y xs + 4*lam*(r - reward I x y xs) +
          surcharge J rows g.periods x y xs + b.change J W (feeL x t) (feeR y t) -
          4*prices g.periods (unit H anchors) := by
  intro J g b ws
  refine ⟨menu_bound I _ _ y zs nn gs H d.fixed pos,?_⟩
  obtain ⟨l,r⟩ := h.intact nn
  have res := d.quota nn pos paths incl
  dsimp only at res
  rw [l,r] at res
  exact res

end Orienteering.Discount.Carve.Band.Boundary
