import Orienteering.CutMetric
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}


def Prefix (x : V) (aa bb : Atom V) :=
  ∀ v, (aa.cell x ↔ aa.cell v) → (bb.cell x ↔ bb.cell v)

def Chain (fs : List (Frame V)) (s : State V) (x y : V) (ds : List (Atom V)) :=
  ∀ a ∈ ds, Block fs s a.cell ∧ ¬(a.cell x ↔ a.cell y)

omit [DecidableEq V] in
theorem Prefix.trans {a b c : Atom V} (ab : Prefix x a b) (bc : Prefix x b c) :
    Prefix x a c := fun v k => bc v (ab v k)

theorem comparable (h : History I A lam fs s)
    (d : Block fs s aa.cell ∧ ¬(aa.cell x ↔ aa.cell y))
    (e : Block fs s bb.cell ∧ ¬(bb.cell x ↔ bb.cell y)) :
    Prefix x aa bb ∨ Prefix x bb aa := by
  by_cases good : Prefix x aa bb
  · exact .inl good
  right
  intro w m
  apply Classical.byContradiction
  intro no
  have bad : ∃ v, (aa.cell x ↔ aa.cell v) ∧ ¬(bb.cell x ↔ bb.cell v) := by
    apply Classical.byContradiction
    intro q
    exact good (fun v a => Classical.byContradiction (fun b => q ⟨v,a,b⟩))
  obtain ⟨v,u,k⟩ := bad
  have := d.2
  have := e.2
  rcases h.nested d.1 e.1 with le | le | away
  · have := @le x; have := @le y; have := @le v; have := @le w; grind
  · have := @le x; have := @le y; have := @le v; have := @le w; grind
  have := @away x; have := @away y; have := @away v; have := @away w; grind

omit [DecidableEq V] in
theorem insert_prefix (ord : ds.Pairwise (Prefix x))
    (cmp : ∀ b ∈ ds, Prefix x aa b ∨ Prefix x b aa) :
    ∃ ls, (aa::ds).Perm ls ∧ ls.Pairwise (Prefix x) := by
  induction ds with
  | nil => exact ⟨[aa],.refl _,by simp⟩
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    rcases cmp b (.head _) with ab | ba
    · refine ⟨_,.refl _,List.pairwise_cons.mpr ⟨?_,ord⟩⟩
      intro v mv
      rcases List.mem_cons.mp mv with rfl | r
      · exact ab
      exact ab.trans (first _ r)
    obtain ⟨ls,p,w⟩ := ih rest (fun _ m => cmp _ (.tail _ m))
    refine ⟨b::ls,(List.Perm.swap b aa bs).trans (.cons _ p),List.pairwise_cons.mpr ⟨?_,w⟩⟩
    intro v mv
    rcases List.mem_cons.mp (p.mem_iff.mpr mv) with rfl | r
    · exact ba
    exact first _ r

theorem sort_chain (h : History I A lam fs s) (c : Chain fs s x y ds) :
    ∃ ls, ds.Perm ls ∧ ls.Pairwise (Prefix x) := by
  induction ds with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons a as ih =>
    obtain ⟨ls,p,ord⟩ := ih (fun _ m => c _ (.tail _ m))
    have cmp := fun b (m : b ∈ ls) => comparable h (c a (.head _)) (c b (.tail _ (p.mem_iff.mpr m)))
    obtain ⟨ks,q,w⟩ := insert_prefix ord cmp
    exact ⟨ks,(p.cons a).trans q,w⟩

end

end Orienteering.Growth.Cuts
