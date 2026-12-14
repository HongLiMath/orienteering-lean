import Orienteering.SeriesStages
import Orienteering.GridEmits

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


abbrev Form (I : Instance V) (b : Plan V) (a₀ : DP.Arc V) :=
  Param.Encodes I b.a b.x b.y b.i b.j a₀

theorem form_entries (mem : a₀ ∈ b.entries I fs xs ys) : Form I b a₀ := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,rfl⟩

theorem form_toward (mem : a₀ ∈ Restricted.toward b I fs s xs) : Form I b a₀ :=
  form_entries mem

theorem form_candidates (mem : a₀ ∈ candidatesFor I b H' fs s) : Form I b a₀ := by
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp h with v | v
  · exact form_toward v
  obtain ⟨z,_,w⟩ := List.mem_flatMap.mp v
  rcases List.mem_append.mp w with k | k
  · exact form_entries (b := reroute b H') k
  exact form_toward (b := reroute b H') k

theorem form_release (mem : a₀ ∈ Return.release I b fs s zs ps) : Form I b a₀ := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons p ps ih =>
    rw [Return.release] at mem
    rcases List.mem_append.mp mem with m | m
    · exact form_entries (List.mem_of_mem_take m)
    exact ih m

theorem form_expansions (mem : a₀ ∈ Return.expansions I b fs s) : Form I b a₀ := by
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp v
  exact form_release v

theorem form_step (mem : a₀ ∈ Mix.oneStep I A b l r rs f w x y) : Form I b a₀ := by
  unfold Mix.oneStep at mem
  split at mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
    exact ⟨_,rfl⟩
  exact False.elim (List.not_mem_nil mem)

theorem form_series (mem : a₀ ∈ Mix.series I A b l r rs f w es) : Form I b a₀ := by
  induction es generalizing w with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [Mix.series] at mem
    rcases List.mem_append.mp mem with h | h
    · exact form_step h
    exact ih h

theorem form_walk (mem : a₀ ∈ Mix.walk I A b l r η rs n) : Form I b a₀ := by
  induction n with
  | zero => exact False.elim (List.not_mem_nil mem)
  | succ k ih =>
    rw [Mix.walk] at mem
    rcases List.mem_append.mp mem with h | h
    · exact form_series h
    exact ih h

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
