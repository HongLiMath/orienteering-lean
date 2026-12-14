import Orienteering.CutDuring

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

variable (h : Local I S s q) (cs : Closed S s) (cq : Closed S q)


omit [DecidableEq V] in
theorem root_test (a : Sound I A s) (b : Sound I A q) (cs : Closed S s) (cq : Closed S q)
    (hr : S z) (v : V) (e : q.rep (s.rep v) = z) : S v :=
  (cs.root a v).mp ((cq.root b (s.rep v)).mp (e.symm ▸ hr))

include h cq cs in
theorem Local.small (a : Sound I A s) (valid : Sound I A q) (clean : Clear I q)
    (act : Action I s b) (after : Closed S b) : Local I S b q := by
  cases act with
  | retire => exact ⟨h.refines,h.age,h.cash⟩
  | @merge x y ne tight =>
    have inSync : S x ↔ S y := by
      have eq : (s.merge I x y).rep x = (s.merge I x y).rep y :=
        (joined ..).mpr (.inr (.inl ⟨rfl,rfl⟩))
      exact ⟨after eq,after eq.symm⟩
    have eq (m : S x) : q.rep x = q.rep y := by
      by_cases e : q.rep x = q.rep y
      · exact e
      have := clean.edges x y e
      have := h.age x m
      have := h.age y (inSync.mp m)
      grind
    refine ⟨?_,h.age,?_⟩
    · intro u v hu e
      rcases (joined ..).mp e with uv | ⟨ux,vy⟩ | ⟨uy,vx⟩
      · exact h.refines hu uv
      · have hx := cs ux hu
        exact (h.refines hu ux).trans ((eq hx).trans (h.refines (inSync.mp hx) vy.symm))
      have hx := inSync.mpr (cs uy hu)
      exact (h.refines hu uy).trans ((eq hx).symm.trans (h.refines hx vx.symm))
    intro r m hr fin
    rw [move_cash _ a ne,group_sub,group_add,group_delta,group_delta]
    have low := h.cash _ m hr fin
    by_cases hx : S x
    · rw [h.rep a hx,h.rep a (inSync.mp hx),eq hx]
      grind
    have nx : q.rep (s.rep x) ≠ r := fun e => hx (root_test a valid cs cq hr _ e)
    have ny : q.rep (s.rep y) ≠ r := fun e => hx (inSync.mpr (root_test a valid cs cq hr _ e))
    rw [if_neg nx,if_neg ny]
    grind

include h cq in
theorem Local.large (a : Sound I A q) (act : Action I q c) (after : Closed S c) :
    Local I S s c := by
  cases act with
  | retire => exact ⟨h.refines,h.age,h.cash⟩
  | @merge x y ne tight =>
    refine ⟨fun _ _ m e => (joined ..).mpr (.inl (h.refines m e)),h.age,?_⟩
    intro r m hr fin
    simp [State.merge] at m fin
    rw [group_merge _ _ _ _ m.2]
    simp only [State.merge,column_eq]
    split
    · next eq =>
      rw [if_pos eq] at fin
      have hx : S (q.rep x) := eq ▸ hr
      have hy : S y := after ((joined ..).mpr (.inr (.inl ⟨rfl,rfl⟩))) ((cq.root a x).mp hx)
      have := h.cash _ (a.listed x) hx fin.1
      have := h.cash _ (a.listed y) ((cq.root a y).mpr hy) fin.2
      grind
    · next e =>
      rw [if_neg e] at fin
      exact h.cash _ m.1 hr fin

end Orienteering.Growth.Cuts
