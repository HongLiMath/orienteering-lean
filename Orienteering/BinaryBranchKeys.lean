import Orienteering.BinaryEndpoints

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}


theorem endpoints_fixed (cfg : Landmarks.Config) (I : Instance V) (s t : V)
    (R : Rat) (ps : List (Port V)) (v : o ∈ cfg.fixedAt I s t R ps) :
    o.src ≤ ps.length+1 := by
  obtain ⟨i,m,h⟩ := List.mem_flatMap.mp v
  obtain ⟨j,_,u⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,z⟩ := List.mem_flatMap.mp u
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp z
  exact Nat.le_of_lt_succ (List.mem_range.mp m)

theorem endpoints_field {u : Query V} (I : Instance V) (s t : V)
    (ps : List (Port V)) (R cap g : Rat) (v : u ∈ fieldQueries I s t ps R cap g) :
    u.i ≤ ps.length+1 := by
  obtain ⟨i,h,l⟩ := List.mem_flatMap.mp v
  obtain ⟨j,_,y⟩ := List.mem_flatMap.mp l
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp y
  exact Nat.le_of_lt_succ (List.mem_range.mp h)

theorem endpoints_large (cfg : Landmarks.Config) (I : Instance V) (s t : V)
    (R : Rat) : Endpoints ((cfg.wholeBook I s t R).network I s t) := by
  let ps := (cfg.wholeBook I s t R).ports
  apply endpoints_book
  · intro o m
    exact endpoints_fixed cfg I s t R ps m
  intro u v
  exact endpoints_field I s t ps R (Accuracy.extent I R) (Accuracy.stepSize I R) (u := u) v

theorem endpoints_lane (σ : Calibration.Choice) (I : Instance V) (s t : V)
    (pos : 0 < R) (j : Mode) : Endpoints (Calibration.lane σ I s t pos j) :=
  endpoints_outer I s t (Calibration.draft σ I s t j pos) (RouteTable.steps I (stepsize σ)) R

end Orienteering.Binary
