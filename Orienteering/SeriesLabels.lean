import Orienteering.SeriesPort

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


theorem walk_valid (I : Instance V) (a : V) (board : DP.Labels V) (i j : Nat)
    (y : V) (p : List V) (sub : board.past i ⊆ board.past j) :
    let vs := route (board.vertex i) y p
    ArcData I board a (emitAt I a board ⟨i,j,.walk y p⟩) (p ++ [y]) (fresh board i j vs) := by
  let x := board.vertex i
  let z := board.vertex j
  let vs := route x y p
  refine ⟨rfl,?_,sub,?_,?_,?_,Rat.le_refl⟩
  · change length I x z (p ++ [y]) + I.d a x - I.d a z ≤
      length I x y p + I.d a x - I.d a y + 2*Grid.step I a y z
    rw [join_length I x y z p []]
    have := Grid.step_nonneg I a y z
    simp only [Grid.step,length] at this ⊢
    grind
  · exact fun _ m => (fresh_mem.mp m).2.1
  · exact fun _ m => (fresh_mem.mp m).2.2
  intro v mv
  have k : v ∈ vs := (fresh_mem.mp mv).1
  change v ∈ x :: ((p ++ [y]) ++ [z])
  exact (List.mem_cons.mp k).elim (fun eq => List.mem_cons.mpr (.inl eq))
    (fun m => List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl m))))

theorem networkAt_valid (I : Instance V) (a b : V) (ports : List (Port V)) (proposals : List (Proposal V)) :
    Valid I a b (networkAt I a b ports proposals) (labels I a b ports) := by
  let board := labels I a b ports
  have test (e) (m : e ∈ (networkAt I a b ports proposals).arcs) :
      ∃ o : Proposal V, o.dst ≤ ports.length + 1 ∧
        board.past o.src ⊆ board.past o.dst ∧ emitAt I a board o = e := by
    obtain ⟨o,mem,eq⟩ := List.mem_map.mp m
    exact ⟨o,(acceptable.mp (List.mem_filter.mp mem).2).1,(acceptable.mp (List.mem_filter.mp mem).2).2,eq⟩
  refine ⟨by simp [labels,atPort],?_,?_,?_⟩
  · simp [labels,networkAt,atPort]
  · intro e m
    obtain ⟨⟨i,j,act⟩,bound,_,rfl⟩ := test e m
    cases act <;> exact bound
  intro e m
  obtain ⟨⟨i,j,act⟩,_,sub,rfl⟩ := test e m
  cases act with
  | link =>
    refine ⟨[],[],rfl,Rat.le_refl,sub,by simp,by simp,by simp,?_⟩
    rw [Strip.value_empty]
    exact Rat.le_refl
  | walk y p => exact ⟨_,_,walk_valid I a board i j y p sub⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
