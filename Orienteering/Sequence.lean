import Orienteering.Degree
import Orienteering.Compare

namespace Orienteering.Prune
variable {V : Type} {T : Hierarchy V} {E G H : Graph V} {U M K L J F : Region V}
    {v r x y : V}

/-- Data available at each actual deletion. Every partition here may
be chosen after fixing the deletion sequence. -/
structure Point (T : Hierarchy V) (E G : Graph V) (M F S : Region V) (v : V)
    : Prop extends AtLeaf T G M F S v where
  retained : Sub F M
  degree : ∀ {ac idle es}, Partition T G F ac idle es →
    (∀ D ∈ ac ++ idle, Connected E M D) →
    mass es ac + 2 * chainUnit ac v S ≤ 2 * ac.length

def Charged (T : Hierarchy V) (E G : Graph V) (M F : Region V) (v : V) :=
  ∃ S, Point T E G M F S v

theorem Steps.inherit {P Q : Region V → V → Prop} (run : Steps P F K)
    (kept : Inherited G M F)
    (change : ∀ {W v}, Inherited G M W → P W v → Q W v ∧ Leaf G W (one v)) :
    Steps Q F K := by
  induction run with
  | stop => exact .stop _
  | del live step _ ih =>
    obtain ⟨q,e⟩ := change kept step
    exact .del live q (ih (kept.remove e))

theorem charged_edges (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (other : Connected H U full)
    (diff : ∀ ⦃i j⦄, U i → U j → H.edge i j → (plus E x y).edge i j)
    (small : Blocks T E U K) (ks : Stable T E K)
    (large : Blocks T H U L) (ls : Stable T H L) (strict : ¬ Sub L K) :
    ∃ M G, Sub M U ∧ Sub L M ∧
      (∀ ⦃i j⦄, M i → M j → G.edge i j → (plus E x y).edge i j) ∧
      Steps (Charged T E G M) M K := by
  obtain ⟨W,Z,sub,inc,⟨edges,D,ref,same,_,path⟩,ft,ct⟩ :=
    compare_edges vs all safe root tree conn blocks other diff small ks large ls strict
  refine ⟨W,Z,sub,inc,edges,?_⟩
  apply path.inherit (G := Z) (M := W) ⟨fun _ t => t,fun _ t => t⟩
  rintro R i kept ⟨S,d,span⟩
  exact ⟨⟨S,d,kept.1,fun p c => exchange_degree ref same ft ct kept d span p c⟩,d.leaf⟩

theorem charged_rule (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r) (tree : Forest E U)
    (conn : Connected E U full) (blocks : Compatible T E U)
    (small : Blocks T E U K) (ks : Stable T E K) (D : Region V)
    (large : Blocks (select T (fun A => A ≠ D)) E U L)
    (ls : Stable (select T (fun A => A ≠ D)) E L) :
    Steps (Charged T E E L) L K := by
  have h := compare_rule vs all safe root tree conn blocks small ks D large ls
  apply h.inherit (G := E) (M := L) ⟨fun _ t => t,fun _ t => t⟩
  rintro R i kept ⟨S,d⟩
  refine ⟨⟨S,d,kept.1,?_⟩,d.leaf⟩
  intro ac idle es part ok
  exact tree_degree (tree.restrict (kept.1.trans large.sub)) d part
    (fun _ h => kept.2 _ (ok _ h))

end Orienteering.Prune
