import Orienteering.SeriesColumn
import Orienteering.ByRecords

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}


def creditAt (cols : List (Column V)) (l : Rat) :=
  total (fun c => (c.pick l).credit) cols

def row (cols : List (Column V)) (ε l r : Rat) : DP.Stage V :=
  ⟨4*l,ε,cols.map (fun c => c.atPair l r)⟩

def stages (cols : List (Column V)) (ε : Rat) (xs : List Rat) :=
  (neighbors xs).map fun p => row cols ε p.1 p.2

omit [DecidableEq V] in
theorem row_eq (cols : List (Column V)) (ε l r : Rat) :
    let ss := (row cols ε l r).slots
    DP.lo ss = creditAt cols l ∧ DP.hi ss = creditAt cols r ∧
    DP.target ss = total Column.target cols ∧ DP.base ss = total Column.base cols := by
  induction cols with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons c cols ih =>
    simp only [row,lo,hi,creditAt,target,DP.base,List.map_cons,total] at *
    obtain ⟨a,b,h,k⟩ := ih
    rw [a,b,h,k]
    exact ⟨rfl,rfl,rfl,rfl⟩

omit [DecidableEq V] in
theorem last_row (h : ∀ c ∈ cols, Coherent grid₀ endPrice ε c) :
    total Column.target cols ≤ creditAt cols endPrice :=
  Prune.Path.compare_sum _ _ _ (fun c m => (h c m).2)

omit [DecidableEq V] in
theorem stage_chain (cols : List (Column V)) (quota ε l endPrice : Rat) (xs : List Rat)
    (last : quota ≤ creditAt cols endPrice) :
    DP.Chain quota (creditAt cols l) (stages cols ε (l::(xs ++ [endPrice]))) := by
  induction xs generalizing l with
  | nil =>
    rw [← (row_eq cols ε l endPrice).1]
    change DP.Chain _ _ [row cols ε l endPrice]
    apply DP.Chain.step
    rw [(row_eq cols ε l endPrice).2.1]
    exact .done last
  | cons r xs ih =>
    rw [← (row_eq cols ε l r).1]
    change DP.Chain _ _ (row cols ε l r :: stages cols ε (r::(xs ++ [endPrice])))
    apply DP.Chain.step
    rw [(row_eq cols ε l r).2.1]
    exact ih r

omit [DecidableEq V] in
theorem row_priced (h : ∀ c ∈ cols, Coherent grid₀ endPrice ε c)
    (pair : Consecutive grid₀ l r) (nn : 0 ≤ ε)
    (eq : total Column.target cols = quota) (pay : total Column.base cols + ε ≤ res) :
    DP.Priced quota res (row cols ε l r) := by
  obtain ⟨_,_,a,k⟩ := row_eq cols ε l r
  refine ⟨?_,a.trans eq,nn,by rw [k]; exact pay⟩
  intro s m
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
  exact (h c mem).1 l r pair

omit [DecidableEq V] in
theorem stage_list (h : ∀ c ∈ cols, Coherent (grid js limit η m) (top limit js) ε c)
    (eq : total Column.target cols = quota) :
    ∃ s ss, stages cols ε (grid js limit η m) = s :: ss ∧
      s.price = 0 ∧ DP.Chain quota (lo s.slots) (s::ss) := by
  obtain ⟨ys,eq'⟩ := first_last js limit η m
  have ch := stage_chain cols quota ε 0 (top limit js) ys (eq ▸ last_row h)
  rw [← eq'] at ch
  have nonempty : stages cols ε (grid js limit η m) ≠ [] := by
    rw [eq']
    cases ys <;> simp [stages,neighbors]
  have first : ∀ s ss, stages cols ε (grid js limit η m) = s :: ss → s.price = 0 := by
    intro s ss w
    rw [eq'] at w
    cases ys <;> simp only [List.cons_append,List.nil_append,stages,neighbors,List.map_cons,
      List.cons.injEq] at w <;> rw [← w.1] <;> exact Rat.mul_zero _
  have beginAt {a : Rat} {s : DP.Stage V} {ss : List (DP.Stage V)}
      (h : DP.Chain quota a (s::ss)) : DP.Chain quota (lo s.slots) (s::ss) := by
    cases h with
    | step tail => exact .step tail
  cases eqs : stages cols ε (grid js limit η m) with
  | nil => exact False.elim (nonempty eqs)
  | cons s ss =>
    rw [eqs] at ch
    exact ⟨s,ss,rfl,first _ _ eqs,beginAt ch⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
