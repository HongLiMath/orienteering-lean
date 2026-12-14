import Orienteering.CutSorting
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

variable {F : Rat → Rat} {offset : Rat}


def mass (ds : List (Atom V)) (g : Region V → Rat) :=
  total (fun a => g a.cell * a.price) ds

def Below (ds levels : List (Atom V)) :=
  ∀ g : Region V → Rat, (∀ D, 0 ≤ g D) → mass levels g ≤ mass ds g

def Contracts (F : Rat → Rat) :=
  ∀ ⦃a b⦄, a ≤ b → F a ≤ F b ∧ F b-F a ≤ b-a

omit [DecidableEq V] in
theorem load_none (same : ∀ a ∈ ds, a.cell x ↔ a.cell v) :
    load ds (x,v) = 0 := by
  refine Eq.trans (congr_total ds ?_) (sum_zero _)
  intro a m
  simp only [indicator,if_pos (same a m),Rat.zero_mul]

omit [DecidableEq V] in
theorem Below.zero (sub : Below ds levels)
    (none : load ds (x,v) = 0) : load levels (x,v) = 0 := by
  have le : load levels (x,v) ≤ load ds (x,v) := sub (across x v) (fun D => (across_bounds x v D).1)
  have pos : 0 ≤ load levels (x,v) := total_nonneg _
    (fun a _ => Rat.mul_nonneg (across_bounds x v a.cell).1 a.nonneg)
  grind

omit [DecidableEq V] in
theorem Below.step (h : Below ds levels) (le : bb.price ≤ aa.price) (eq : bb.cell = aa.cell) :
    Below (aa::ds) (bb::levels) := by
  intro g nn
  have low := h g nn
  have := Rat.mul_le_mul_of_nonneg_left le (nn aa.cell)
  simp only [mass,total,eq] at low ⊢
  grind

omit [DecidableEq V] in
theorem increment (inc : Contracts F) (a u : Rat) (nn : 0 ≤ a) :
    0 ≤ F (u+a) - F u ∧ F (u+a) - F u ≤ a := by
  have := inc (show u ≤ u+a by grind)
  grind

/- In order of inclusion, each vertex is outside an initial
segment of the cuts. A change of scale telescopes on every such segment. -/
omit [DecidableEq V] in
theorem shrink (inc : Contracts F) (ord : ds.Pairwise (Prefix x))
    (chain : Chain fs s x y ds) (u : Rat) :
    ∃ ls, Chain fs s x y ls ∧ Below ds ls ∧
      ∀ v, load ls (x,v) = F (u + load ds (x,v)) - F u := by
  induction ds generalizing u with
  | nil => exact ⟨[],fun _ m => False.elim (List.not_mem_nil m),fun _ _ => Rat.le_refl,fun v => by
      simp only [load,total,Rat.add_zero]; grind⟩
  | cons a ds ih =>
    obtain ⟨before,order⟩ := List.pairwise_cons.mp ord
    obtain ⟨ls,c,sub,h⟩ := ih order (fun _ m => chain _ (.tail _ m)) (u+a.price)
    obtain ⟨pos,le⟩ := increment inc _ u a.nonneg
    let b : Atom V := ⟨a.cell,_,pos⟩
    refine ⟨b::ls,?_,sub.step le rfl,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl | r
      · exact chain a (.head _)
      exact c _ r
    intro v
    by_cases e : a.cell x ↔ a.cell v
    · have z := load_none (ds := ds) (x := x) (v := v) (fun d m => before d m v e)
      have zl := sub.zero z
      simp only [load,total,b,indicator,if_pos e,Rat.zero_mul,Rat.zero_add] at zl z ⊢
      rw [zl,z,Rat.add_zero]; grind
    have he := h v
    simp only [load,total,b,indicator,if_neg e,Rat.one_mul] at he ⊢
    rw [he,Rat.add_assoc u]
    grind

end

end Orienteering.Growth.Cuts
