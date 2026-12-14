import Orienteering.SeriesLift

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

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {board : DP.Labels V} {offer : Proposal V} {ports : List (Port V)}
    {proposals : List (Proposal V)} {b₀ : V}

variable {Y₀ : Type} {restore : Y₀ → Option V} {source : Column Y₀}
    {initial : DP.Slot Y₀} {raw : DP.Arc Y₀} {commonPrice offset : Rat}

variable [DecidableEq Y₀] {J₀ : Instance Y₀} {u₀ w₀ : Y₀} {tr : List Y₀} {z' : V}
    {plan : Plan Y₀} {layout : Layout Y₀} {flags : Y₀ → Bool} {scheme : Scheme Y₀}


/-- Artificial vertices have no prize. Distinct positive prizes
have distinct images, even when many zero-prize vertices disappear. -/
structure Projection (J : Instance Y₀) (I : Instance V) (restore : Y₀ → Option V)
    (board : DP.Labels V) (i j : Nat) : Prop where
  dist : ∀ u v x y, restore u = some x → restore v = some y → I.d x y ≤ J.d u v
  paid : ∀ u, 0 < J.w u → ∃ x, restore u = some x ∧ J.w u ≤ I.w x ∧
    x ∉ board.past i ∧ x ∈ board.past j
  distinct : ∀ u v, 0 < J.w u → 0 < J.w v → restore u = restore v → u = v

variable (pr : Projection J₀ I restore board i₀ i₁)

include pr in
omit [DecidableEq V] [DecidableEq Y₀] in
theorem Projection.length_le (left : restore u₀ = some x) (right : restore w₀ = some y)
    (p : List Y₀) :
    length I x y (p.filterMap restore) ≤ length J₀ u₀ w₀ p := by
  induction p generalizing u₀ x with
  | nil => exact pr.dist _ _ _ _ left right
  | cons v p ih =>
    cases r : restore v with
    | none =>
      rw [List.filterMap_cons,r]
      exact Rat.le_trans (ih left) (hop J₀ u₀ v w₀ p)
    | some w =>
      have := pr.dist _ _ _ _ left r
      have := ih r
      simp only [List.filterMap_cons,r,length]
      grind

omit [DecidableEq Y₀] in
theorem prize (I : Instance V) (x : V) : I.w x ≤ value I [x] := by
  have aux (xs : List V) :
      0 ≤ Orienteering.collect I [x] xs ∧ (x ∈ xs → I.w x ≤ Orienteering.collect I [x] xs) := by
    induction xs with
    | nil => simp [Orienteering.collect,Rat.le_refl]
    | cons u xs ih =>
      have := I.positive u
      simp only [Orienteering.collect,List.mem_cons]
      split <;> grind
  exact (aux _).2 (I.complete x)

include pr in
theorem Projection.collect_le (visits : List Y₀) (xs : List Y₀) (nd : xs.Nodup)
    (ys : List V) (maps : ∀ u ∈ xs, u ∈ visits → 0 < J₀.w u → ∀ x, restore u = some x → x ∈ ys) :
    Orienteering.collect J₀ visits xs ≤ value I ys := by
  induction xs generalizing ys with
  | nil => exact Program.value_nonneg I ys
  | cons v xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [Orienteering.collect]
    have rest := ih nd ys (fun u h => maps u (.tail _ h))
    by_cases pos : 0 < J₀.w v
    · by_cases visit : v ∈ visits
      · obtain ⟨x,eq,wt,_,_⟩ := pr.paid v pos
        have mx := maps v (.head _) visit pos x eq
        let zs := ys.filter fun z => decide (z ≠ x)
        have tail := ih nd zs (by
          intro u m mu hi z e
          refine List.mem_filter.mpr ⟨maps u (.tail _ m) mu hi z e,decide_eq_true ?_⟩
          rintro rfl
          exact out ((pr.distinct u v hi pos (e.trans eq.symm)) ▸ m))
        have both := disjoint_credit I (xs := [x]) (ys := zs) (zs := ys)
          (by simpa using mx) (List.filter_sublist.subset)
          (by simp [zs])
        have := prize I x
        rw [if_pos visit]
        grind
      rw [if_neg visit,Rat.zero_add]
      exact rest
    split <;> grind

include pr in
theorem Projection.value_le (xs : List Y₀) :
    value J₀ xs ≤ value I (fresh board i₀ i₁ (xs.filterMap restore)) := by
  apply pr.collect_le xs _ J₀.once
  intro u _ m pos x eq
  obtain ⟨y,h,_,away,inside⟩ := pr.paid u pos
  obtain rfl := Option.some.inj (h.symm.trans eq)
  exact fresh_mem.mpr ⟨List.mem_filterMap.mpr ⟨_,m,eq⟩,away,inside⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
