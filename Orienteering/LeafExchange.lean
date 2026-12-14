import Orienteering.LeafOrient

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {x y : V} {b : Wood V}

def augmentedSet (f : Wood V) (ps : List (V → Bool)) (xs : List V) (x y : V) :=
  survivors (augment f x y) ps xs

def exchangePlan (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (x y : V) :=
  orient I f bs ps (augmentedSet f ps xs x y) x y

omit [DecidableEq V] in
theorem follow (a : Blocks T E U F) (b : Blocks T E F Z) : Blocks T E U Z := by
  induction a with
  | stop => exact b
  | cut r e _ ih => exact .cut r e (ih b)

/-- Start by pruning the one-edge augmentation. The resulting vertex
set contains both pruned trees. All subsequent choices are executable. -/
theorem exchange_order (I : Instance V) (h : Lists T bs ps)
    (safe : Safe T v) (root : members xs v)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs)) (other : Connected b.graph (members xs) full)
    (diff : ∀ ⦃i j⦄, members xs i → members xs j → b.graph.edge i j → (plus f.graph x y).edge i j)
    (strict : ¬ Prune.Sub (members (survivors b ps xs)) (members (survivors f ps xs))) :
    let M := members (augmentedSet f ps xs x y)
    let K := members (survivors f ps xs)
    let L := members (survivors b ps xs)
    let g := (exchangePlan I f bs ps xs x y).1
    let vs := (exchangePlan I f bs ps xs x y).2
    Prune.Sub M (members xs) ∧ Prune.Sub L M ∧
      (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph x y).edge i j) ∧
      Forest g.graph M ∧ Connected g.graph M full ∧
      Order (Charged T f.graph g.graph M) M K vs := by
  let ys := augmentedSet f ps xs x y
  let M := members ys
  let K := members (survivors f ps xs)
  obtain ⟨small,ks⟩ := survivors_ok f xs h.2
  obtain ⟨large,ls⟩ := survivors_ok b xs h.2
  obtain ⟨aug,ms⟩ := survivors_ok (augment f x y) xs h.2
  rw [augment_graph] at aug ms
  have lm := aug.preserve large.sub (large.root safe root) safe (large.connected other) ls
    (fun _ _ li lj => diff (large.sub li) (large.sub lj))
  have neq : M ≠ K := by
    intro eq
    apply strict
    intro w t
    change K w
    rw [← eq]
    exact lm t
  obtain ⟨mx,my'⟩ := link_survives safe root conn small ks aug ms neq
  have raw := aug.keep_link mx my'
  have cm := raw.connected conn
  have cblock : Compatible T f.graph M := fun _ _ d b s => raw.connected (blocks d b s)
  obtain ⟨path,js⟩ := survivors_ok f ys h.2
  have eq := small.unique (follow raw path) conn root safe ks js
  rw [← eq] at path
  exact ⟨raw.sub,lm,orient_ok I h safe (raw.root safe root)
    (tree.restrict raw.sub) cm cblock mx my' ms path ks neq⟩

theorem exchange_trace (I : Instance V) (h : Lists T bs ps)
    (safe : Safe T v) (root : members xs v)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs)) (other : Connected b.graph (members xs) full)
    (diff : ∀ ⦃i j⦄, members xs i → members xs j → b.graph.edge i j → (plus f.graph x y).edge i j)
    (rise : rewardSet I (members (survivors f ps xs)) < rewardSet I (members (survivors b ps xs))) :
    let M := members (augmentedSet f ps xs x y)
    let K := members (survivors f ps xs)
    let L := members (survivors b ps xs)
    let g := (exchangePlan I f bs ps xs x y).1
    let vs := (exchangePlan I f bs ps xs x y).2
    Prune.Sub M (members xs) ∧ Prune.Sub L M ∧
      (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph x y).edge i j) ∧
      Forest g.graph M ∧ Connected g.graph M full ∧
      Trace (Charged T f.graph g.graph M) M K (states M vs) ∧ vs.length ≤ I.vertices.length := by
  have strict : ¬ Prune.Sub (members (survivors b ps xs)) (members (survivors f ps xs)) :=
    fun t => Rat.not_le.mpr rise (rewardSet_mono I t)
  obtain ⟨sub,lm,edges,acyclic,whole,o⟩ := exchange_order I h safe root tree conn blocks other diff strict
  exact ⟨sub,lm,edges,acyclic,whole,o.trace,o.length I⟩

end Wood

end Orienteering.Growth.Param
