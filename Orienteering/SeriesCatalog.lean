import Orienteering.SeriesJoint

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


variable {g : Rat} {base : V → Bool} {r₀ : Ring V} {slice : Slice V}

theorem follow_size (I : Instance V) (f : Wood V) (x y : V) (n : Nat) :
    (Discount.follow I f x y n).length ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Discount.follow]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    rw [List.length_cons]
    exact Nat.succ_le_succ (ih _)

omit [DecidableEq V] in
theorem stop_size (I : Instance V) (x : V) (g : Rat) (es : Pairs V) :
    (stopAt I x g es).arcs.length ≤ es.length := by
  induction es generalizing x g with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [stopAt,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.succ_le_succ (ih _ _)

theorem slice_size (mem : slice ∈ Reserve.catalog I A lam g base) :
    slice.trip.arcs.length ≤ I.vertices.length := by
  obtain ⟨w,_,eq⟩ := List.mem_filterMap.mp mem
  unfold own segment at eq
  cases v : startPoint I base w with
  | none => simp [v] at eq
  | some a =>
    cases k : farPoint I w g a with
    | none => simp [v,k] at eq
    | some b =>
      simp [v,k] at eq
      subst slice
      exact Nat.le_trans (stop_size ..) (follow_size ..)

theorem ring_size (mem : r₀ ∈ linksFor I.vertices (Reserve.catalog I A lam g base)) :
    (Window.closedTrip r₀).arcs.length ≤ 2*I.vertices.length+4 := by
  obtain ⟨x,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,mu,h⟩ := List.mem_flatMap.mp m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp h
  have := slice_size mu
  have := slice_size mv
  simp only [Window.closedTrip,Ring.arcs,closed,backwards,List.length_map,List.length_reverse,
    List.length_cons,List.length_append,List.length_nil]
  omega

omit [DecidableEq V] in
theorem system_length {U : Type} {xs ys : List U} (m : ys ∈ systems xs n) :
    ys.length = n ∧ ys ⊆ xs := by
  induction n generalizing ys with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,List.nil_subset _⟩
  | succ k ih =>
    obtain ⟨x,mx,v⟩ := List.mem_flatMap.mp m
    obtain ⟨us,mu,rfl⟩ := List.mem_map.mp v
    obtain ⟨e,sub⟩ := ih mu
    exact ⟨by simp [e],List.cons_subset.mpr ⟨mx,sub⟩⟩

theorem catalog_length (m : ts ∈ catalogAt I A lam g base n) :
    ts.length = n ∧ (arcs ts).length ≤ n*(2*I.vertices.length+4) := by
  obtain ⟨rs,mr,rfl⟩ := List.mem_map.mp m
  obtain ⟨eq,sub⟩ := system_length mr
  constructor
  · rw [List.length_map,eq]
  rw [arcs,List.flatMap_map,← eq]
  exact flat_bound (fun _ me => ring_size (sub me))

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
