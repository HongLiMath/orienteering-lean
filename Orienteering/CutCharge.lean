import Orienteering.CutIntact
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

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}


def eligible (q : State V) (flags : List (V → Bool)) (a : Atom V) :=
  0 < a.price ∧ Intact q a.cell ∧ Listed flags a.cell

omit [DecidableEq V] in
theorem one_band (sep : ¬(aa.cell x ↔ aa.cell y)) (joined : Merged q ins)
    (flags : List (V → Bool)) :
    2 * excluded x y ins aa + missed x y ins (eligible q flags) aa ≤
      2 * (broken q aa.cell * aa.price) + skipped flags aa.cell * aa.price := by
  have pn := aa.nonneg
  by_cases safe : Intact q aa.cell
  · have gd : good x y ins aa := ⟨sep,intact_zero safe joined⟩
    rw [excluded,if_pos gd,broken,if_pos safe]
    simp only [missed,eligible,skipped]
    split <;> split <;> grind
  have never : ¬ eligible q flags aa := fun z => safe z.2.1
  rw [broken,if_neg safe]
  unfold excluded missed skipped
  split <;> split <;> split <;> grind

omit [DecidableEq V] in
theorem charged (chain : Chain fs s x y ds) (joined : Merged q ins)
    (flags : List (V → Bool)) :
    2 * total (excluded x y ins) ds + total (missed x y ins (eligible q flags)) ds ≤
      2 * mass ds (broken q) + mass ds (skipped flags) := by
  unfold mass
  rw [← total_scale,← total_scale,← add_sum,← add_sum]
  apply sum_le
  intro d m
  exact one_band (chain d m).2 joined flags

def Around (I : Instance V) (x y : V) (ρ : Rat) (xs : List V)
    (H : Pairs V) (flags : List (V → Bool)) :=
  ∃ f ∈ flags, ¬(f x = true ↔ f y = true) ∧
    count (fun z => f z = true) (steps x y xs) = 1 ∧
    ClearEnds I x y ρ (fun z => f z = true) ∧ ∀ e ∈ H, f e.1 = f e.2

omit [DecidableEq V] in
theorem blocked_around (h : ¬ Around I x y ρ xs H flags)
    (split : (ins++outs).Perm (steps x y xs))
    (ok : ∀ d ∈ ds, 0 < d.price → ClearEnds I x y ρ d.cell)
    (joined : Merged q H) :
    Maximal x y ins outs (eligible q flags) ds := by
  intro d m gd listed one
  obtain ⟨pos,safe,f,u,eq⟩ := listed
  have same : (fun z => f z = true) = d.cell := funext fun z => propext (eq z)
  have ct : count d.cell (steps x y xs) = 1 := by
    have e : count d.cell (ins++outs) = count d.cell (steps x y xs) := sum_perm _ split
    rw [← e,count_split,gd.2,Rat.zero_add,one]
  apply h
  refine ⟨f,u,?_,by rw [same]; exact ct,by rw [same]; exact ok _ m pos,?_⟩
  · rw [eq,eq]; exact gd.1
  intro e me
  have := safe e.1 e.2 (joined e me)
  rw [← eq,← eq] at this
  grind

omit [DecidableEq V] in
theorem remaining (h : ins.Sublist outs) : ∃ es, (ins++es).Perm outs := by
  induction h with
  | slnil => exact ⟨[],.refl _⟩
  | cons a _ ih =>
    obtain ⟨es,perm⟩ := ih
    exact ⟨a::es,List.perm_middle.trans (perm.cons a)⟩
  | cons₂ a _ ih =>
    obtain ⟨es,perm⟩ := ih
    exact ⟨es,perm.cons a⟩

end

end Orienteering.Growth.Cuts
