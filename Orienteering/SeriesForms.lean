import Orienteering.SeriesFormat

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


theorem form_table (mem : a₀ ∈ Return.table I A b l r η m) : Form I b a₀ := by
  rcases List.mem_append.mp mem with w | w
  · rcases List.mem_append.mp w with m | m
    · rcases List.mem_append.mp m with k | k
      · exact form_expansions k
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp k
      exact form_walk h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp m
    exact form_release h
  exact form_expansions w

theorem form_menu (mem : a₀ ∈ Series.menu I A b l r η m ms H) : Form I b a₀ := by
  rcases List.mem_append.mp mem with w | w
  · obtain ⟨e,_,k⟩ := List.mem_flatMap.mp w
    exact form_candidates (b := reroute b e.1) k
  exact form_table (b := reroute b H) w

theorem form_end (mem : a₀ ∈ endpoints I A b cfg lam limit n p₀ d₀) : Form I b a₀ := by
  obtain ⟨ts,_,u⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  exact ⟨_,rfl⟩

theorem form_combined (mem : a₀ ∈ combined I A b cfg l r η limit m n p₀ d₀) :
    Form I b a₀ := by
  rcases List.mem_append.mp mem with w | w
  · rcases List.mem_append.mp w with m | m
    · exact (List.mem_append.mp m).elim (fun z => form_end z) (fun z => form_end z)
    exact form_menu m
  obtain ⟨_,_,z⟩ := List.mem_flatMap.mp w
  obtain ⟨_,_,z⟩ := List.mem_flatMap.mp z
  obtain ⟨_,_,z⟩ := List.mem_flatMap.mp z
  exact form_menu z

theorem form_whole (mem : a₀ ∈ whole I A b cfg η limit m n p₀ js d₀) :
    Form I b a₀ := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp mem
  exact form_combined h

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
