import Orienteering.BandFlowTable

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {H : List (V × V)} {W : Rat} {gs : List (V × V)} {zs anchors : List V}

def ordinary (I : Instance V) (a x y : V) (zs : List V) (t : Rat) (nn : 0 ≤ t)
    (gs H : List (V × V)) (A : V → Bool) (lam : Rat) :=
  let J := common I (I.d a) x zs t nn
  let b := plan I (I.d a) x y zs t gs H
  let fs := (Growth.run J A lam).periods
  let us := Growth.Completion.keep J H fs
  let w := b.choose J us (real J H fs us)
  w.map (retract x (mask I (I.d a) zs t))

private theorem plain_bound {w d u c k b g r l f : Rat}
    (short : w ≤ d) (step : d+u ≤ 2*c+f)
    (bill : c+2*k ≤ b+2*l*r-g) : w+u ≤ 2*b+4*l*r - 2*g + f - 4*k := by
  grind

theorem plain (d : Setup I (I.d a) x y zs t gs H A W)
    (h : Contacts I a R t zs (route x y xs)) (nn : 0 ≤ t)
    (pos : 0 ≤ lam) (paths : Anchored (common I (I.d a) x zs t nn) A H anchors)
    (incl : ∀ z, A z = true → z ∈ route x y xs) :
    let J := common I (I.d a) x zs t nn
    let g := Growth.run J A lam
    let b := plan I (I.d a) x y zs t gs H
    let r := value J (Growth.Completion.keep J H g.periods)
    let w := ordinary I a x y zs t nn gs H A lam
    r ≤ reward I x y w ∧
    ∃ rows, Ledger J A lam g.periods g.last rows ∧
      length I x y w + (I.d a y - I.d a x) ≤
        2*length I x y xs + 4*lam*(r - reward I x y xs) -
          2*slack J.d (J.vertices.flatMap rows) x y xs +
          b.change J W (feeL x t) (feeR y t) - 4*prices g.periods (unit H anchors) := by
  intro J g b r w
  have hist := (record J A pos).1
  obtain ⟨rows,l⟩ := hist.ledger
  have pr := Growth.Completion.pruned hist H
  have span := Growth.connected J pos d.fixed
  have bill := Growth.Completion.comparison l pr d.fixed span paths y xs incl
  have suit := d.install nn
  let us := Growth.Completion.keep J H g.periods
  let es := real J H g.periods us
  obtain ⟨credit,le⟩ := actual_price (b:=b) suit (fun {_} m => pr.fixed m) (Gap.forest_spans pr span)
  obtain ⟨ld,rd⟩ := return_common nn d.last x (b.choose J us es)
  have endpoints : project I (I.d a) x zs t b.y - project I (I.d a) x zs t b.x =
      I.d a y - I.d a x := by
    change project I (I.d a) x zs t y - project I (I.d a) x zs t x = _
    unfold project
    rw [fixed d.last,retract_first]
  rw [endpoints] at le
  refine ⟨?_,rows,l,?_⟩
  · apply Rat.le_trans _ rd
    change value J us ≤ _
    rw [Strip.same_value]
    unfold members at credit
    rw [← credit]
    exact b.valid J _ _
  obtain ⟨lengthEq,rewardEq⟩ := h.intact nn
  rw [← lengthEq,← rewardEq]
  exact plain_bound ld le bill

end Orienteering.Discount.Carve.Band.Boundary
