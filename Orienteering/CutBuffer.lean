import Orienteering.CutWitness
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

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}


variable {T H : Rat}

theorem clipped_low (ht : Range T H ρ) (l : t ≤ 3*ρ) : coord T H ρ t = 0 := by
  have := ht.height
  rw [coord,collapse,if_pos (by grind),clip,if_pos l]

theorem clipped_high (ht : Range T H ρ) (l : H-t ≤ 3*ρ) : coord T H ρ t = 2*T-6*ρ := by
  have := ht.height
  have := ht.later
  rw [coord,collapse,if_neg (by grind),if_neg (by grind),clip,if_neg (by grind)]
  split <;> grind

def ClearEnds (I : Instance V) (x y : V) (ρ : Rat) (D : Region V) :=
  (∀ v, I.d x v ≤ 3*ρ → (D x ↔ D v)) ∧ (∀ v, I.d y v ≤ 3*ρ → (D y ↔ D v))

omit [DecidableEq V] in
theorem no_charge (m : aa ∈ ds) (pos : 0 < aa.price) (zero : load ds (v,w) = 0) :
    aa.cell v ↔ aa.cell w := by
  by_cases e : aa.cell v ↔ aa.cell w
  · exact e
  have le : indicator aa.cell (v,w) * aa.price ≤ load ds (v,w) :=
    one_le ds (fun a _ => Rat.mul_nonneg (across_bounds v w a.cell).1 a.nonneg) m
  rw [indicator,if_neg e,Rat.one_mul,zero] at le
  grind

theorem Layers.clear (lay : Layers fs gs q x y ρ ds)
    (h : History I A lam gs q) (ht : Range (meetTime fs x y) (prices gs (across x y)) ρ)
    (m : aa ∈ ds) (pos : 0 < aa.price) : ClearEnds I x y ρ aa.cell := by
  have := ht.nonneg
  constructor
  · intro v low
    have cost : coordinate gs x y v ≤ I.d x v := sep_le_dist h x y x v
    apply no_charge m pos
    rw [lay.law]
    unfold contracted
    rw [(ends_at gs x y).1,(limits ht).1,clipped_low ht (Rat.le_trans cost low)]
    unfold gap; split <;> grind
  intro v low
  have cost : coordinate gs y x v ≤ I.d y v := sep_le_dist h y x y v
  have eq := flip gs x y v
  have b : prices gs (across x y) - coordinate gs x y v ≤ 3*ρ := by grind
  apply no_charge m pos
  rw [lay.law]
  unfold contracted
  rw [(ends_at gs x y).2,(limits ht).2.1,clipped_high ht b]
  unfold gap; split <;> grind

end

end Orienteering.Growth.Cuts
