import Orienteering.CutChain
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


def takeSep (x y : V) (ds : List (Atom V)) :=
  ds.filter (fun a => decide (¬ (a.cell x ↔ a.cell y)))

def restrictTo (x y : V) (g : Region V → Rat) (D : Region V) :=
  if D x ↔ D y then 0 else g D

omit [DecidableEq V] in
theorem raw_mass (x y : V) (ds : List (Atom V)) (g : Region V → Rat) :
    mass (takeSep x y ds) g = mass ds (restrictTo x y g) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [takeSep,mass,List.filter_cons,total] at ih ⊢
    by_cases e : a.cell x ↔ a.cell y
    · simp only [restrictTo,e,if_true,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,Rat.zero_mul,Rat.zero_add]
      exact ih
    simp only [if_pos (decide_eq_true e),total,ih]
    rw [show restrictTo x y g a.cell = g a.cell from if_neg e]

theorem raw_prices (lg : Ledger I A lam fs s rows) (x y : V) (g : Region V → Rat) :
    mass (takeSep x y (I.vertices.flatMap rows)) g = prices fs (restrictTo x y g) := by
  rw [raw_mass]
  exact lg.measure _

theorem raw_load (lg : Ledger I A lam fs s rows) (x y v : V) :
    load (takeSep x y (I.vertices.flatMap rows)) (x,v) = coordinate fs x y v :=
  raw_prices lg x y (across x v)

theorem raw_chain (lg : Ledger I A lam fs s rows) (x y : V) :
    Chain fs s x y (takeSep x y (I.vertices.flatMap rows)) := by
  intro a m
  obtain ⟨inList,k⟩ := List.mem_filter.mp m
  obtain ⟨v,_,r⟩ := List.mem_flatMap.mp inList
  exact ⟨(lg.valid v a r).1,of_decide_eq_true k⟩

theorem ends_at (fs : List (Frame V)) (x y : V) :
    coordinate fs x y x = 0 ∧ coordinate fs x y y = prices fs (across x y) := by
  refine ⟨sep_self _ _ _ _,?_⟩
  have e : separates x y x y = across x y := by
    funext D; unfold separates across indicator; split <;> grind
  rw [coordinate,sepDist,e]

end

end Orienteering.Growth.Cuts
