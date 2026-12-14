import Orienteering.BandRule

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

open Growth.Completion Prune Param
variable [DecidableEq V] {b : Growth.Completion.Plan V} {J : Instance V}
    {A : V → Bool} {W lam r : Rat} {L F : Gap.Slot V → Rat} {anchors : List V}
    {rows : V → List (Atom V)} {fs : List (Frame V)} {s : Growth.State V}

def candidates (J : Instance V) (b : Growth.Completion.Plan V) (fs : List (Frame V))
    (s : Growth.State V) (rule : V → Bool) :=
  (stages J b fs s rule).map fun z => b.choose J z.1 (real J b.H fs z.1)

theorem candidates_count (hist : History J A lam fs s) (fixed : A b.x)
    (span : ∀ u, s.rep u = s.rep b.x) (rule : V → Bool) :
    (candidates J b fs s rule).length ≤ J.vertices.length := by
  rw [candidates,List.length_map]
  exact stage_count hist fixed span rule

private theorem add_cost {w d u k a b s f : Rat}
    (h : w+d ≤ 2*u + f) (g : 2*u + k ≤ a + b + s) :
    w+d ≤ a + b + s + f - k := by grind

theorem pick (pos : 0 ≤ lam) (hist : History J A lam fs s)
    (suit : Priced J A b t (W + adjustment b J p) L F)
    (span : ∀ u, s.rep u = s.rep b.x)
    (l : Ledger J A lam fs s rows) (paths : Anchored J A b.H anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y xs) (rule : V → Bool)
    (lo : value J (Growth.Completion.keep J b.H fs) < r)
    (hi : r ≤ value J (larger J b.H fs rule)) :
    ∃ w ∈ candidates J b fs s rule, r ≤ reward J b.x b.y w ∧
      length J b.x b.y w + (p b.y - p b.x) ≤
        2*length J b.x b.y xs + 4*lam*(r - reward J b.x b.y xs) +
          surcharge J rows fs b.x b.y xs + b.change J W L F -
          4*prices fs (unit b.H anchors) := by
  obtain ⟨z,m,re,pins,conn,bill⟩ :=
    stage_at pos hist suit.fixed span l paths incl rule lo hi
  obtain ⟨credit,cost⟩ := actual_price suit pins conn
  refine ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,?_,add_cost cost bill⟩
  unfold members at credit
  rw [Strip.same_value,← credit] at re
  exact Rat.le_trans re (b.valid J _ _)

end Orienteering.Discount.Carve.Band.Boundary
