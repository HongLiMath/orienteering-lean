import Orienteering.EdgeBound

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {x y : V} {b w : Wood V}

theorem plan_links (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V)
    (unique : NoRepeat f.links) (missing : ¬ f.graph.edge x y) :
    let g := (exchangePlan I f bs ps xs x y).1
    NoRepeat g.links ∧ g.links.length ≤ f.links.length + 1 := by
  have step {u v : V} (no : ¬ f.graph.edge u v) (ys : List V) :
      NoRepeat (rejoin f ys u v).links ∧ (rejoin f ys u v).links.length ≤ f.links.length + 1 :=
    ⟨replace_distinct unique no,Nat.succ_le_succ (List.length_filter_le _ _)⟩
  unfold exchangePlan orient
  split
  · exact step (fun e => missing (f.graph.symm e)) _
  exact step missing _

def score (I : Instance V) (f : Wood V) (ps : List (V → Bool)) :=
  value I (survivors f ps I.vertices)

theorem score_eq (I : Instance V) (f : Wood V) (ps : List (V → Bool)) :
    score I f ps = rewardSet I (pruneTree I ps f) := Strip.same_value I _

theorem prune_aug (I : Instance V) (h : Lists T bs ps) (safe : Safe T v)
    (a : Tree f) (k : Tree w)
    (diff : ∀ ⦃i j⦄, w.graph.edge i j → (plus f.graph x y).edge i j)
    (rise : score I f ps < score I w ps) :
    Blocks T f.graph full (members (augmentedSet f ps I.vertices x y)) := by
  obtain ⟨small,ks⟩ := pruneTree_spec I f h.2
  obtain ⟨large,ls⟩ := pruneTree_spec I w h.2
  obtain ⟨aug,ms⟩ := pruneTree_spec I (augment f x y) h.2
  rw [augment_graph] at aug ms
  have lm := aug.preserve large.sub (large.root safe trivial) safe (large.connected k.spanning) ls
    (fun _ _ _ _ e => diff e)
  rw [score_eq,score_eq] at rise
  have neq : pruneTree I ps (augment f x y) ≠ pruneTree I ps f := by
    intro eq
    rw [eq] at lm
    exact Rat.not_le.mpr rise (rewardSet_mono I lm)
  obtain ⟨mx,my'⟩ := link_survives safe trivial a.spanning small ks aug ms neq
  exact aug.keep_link mx my'

theorem rising_order (I : Instance V) (h : Lists T bs ps) (safe : Safe T v)
    (a : Tree f) (k : Tree w) (blocks : Compatible T f.graph full)
    (diff : ∀ ⦃i j⦄, w.graph.edge i j → (plus f.graph x y).edge i j)
    (rise : score I f ps < score I w ps) :
    let M := members (augmentedSet f ps I.vertices x y)
    let g := (exchangePlan I f bs ps I.vertices x y).1
    let vs := (exchangePlan I f bs ps I.vertices x y).2
    Blocks T f.graph full M ∧ Prune.Sub (pruneTree I ps w) M ∧
      (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph x y).edge i j) ∧
      Connected g.graph M full ∧
      Order (Charged T f.graph g.graph M) M (pruneTree I ps f) vs := by
  have r := prune_aug I h safe a k diff rise
  rw [score_eq,score_eq] at rise
  have strict : ¬ Prune.Sub (pruneTree I ps w) (pruneTree I ps f) :=
    fun t => Rat.not_le.mpr rise (rewardSet_mono I t)
  have go := exchange_order I (xs := I.vertices) (f := f) (b := w) (x := x) (y := y) h safe
    (I.complete v) (by rw [members_all]; exact a.acyclic) (by rw [members_all]; exact a.spanning)
    (by rw [members_all]; exact blocks) (by rw [members_all]; exact k.spanning)
    (fun _ _ _ _ e => diff e) strict
  exact ⟨r,go.2.1,go.2.2.1,go.2.2.2.2⟩

end Wood

end Orienteering.Growth.Param
