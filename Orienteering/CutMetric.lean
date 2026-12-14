import Orienteering.CutDelete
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


theorem measured (lg : Ledger I A lam fs s rows) (x y v w : V) :
    load ((I.vertices.flatMap rows).map (sepPart x y)) (v,w) = sepDist fs x y v w := by
  rw [sepDist,← lg.measure]
  let ds := I.vertices.flatMap rows
  change load (ds.map (sepPart x y)) (v,w) =
    total (fun a => separates x y v w a.cell * a.price) ds
  suffices ∀ xs : List (Atom V), load (xs.map (sepPart x y)) (v,w) =
      total (fun a => separates x y v w a.cell * a.price) xs from this ds
  intro xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons,load,total] at ih ⊢
    rw [ih]
    simp only [sepPart,separation,separates,across,indicator]
    split <;> split <;> grind

theorem coordinates (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (big : 6*ρ < prices (run I A lam).periods (across x y))
    (lg : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (bands : ∀ v w, load levels (v,w) ≤
        let u := contracted (run I A lam).periods (run (muted I p) A lam).periods x y ρ
        gap (u v) (u w)) (outs : Pairs V) :
    let fs := (run I A lam).periods
    let gs := (run (muted I p) A lam).periods
    Coordinates I.d (I.vertices.flatMap rows) levels x y outs (meetTime fs x y)
      (prices gs (across x y)) ρ (coordinate fs x y) (coordinate gs x y) := by
  have orig := (record I A pos).1
  refine ⟨heights a b pos nn p big,fun v => refined_at I p a b pos v ρ,?_,
    fun e _ => bands e.1 e.2,?_,?_⟩
  · rintro ⟨v,w⟩ _
    rw [measured lg,coordinate_dist orig]
  · rintro ⟨v,w⟩ _
    rw [unpaid,lg.load_eq]
    have := orig.feasible v w
    dsimp only; grind
  rintro ⟨v,w⟩ _
  rw [unpaid,lg.load_eq]
  exact estimates a b pos nn close v w

end

end Orienteering.Growth.Cuts
