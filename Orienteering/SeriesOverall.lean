import Orienteering.SeriesHeight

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


def poolBound (N small : Nat) := (Reserve.choices N)^small + 1
def bankBound (N large : Nat) := (Reserve.choices N)^large + (Reserve.choices N)^large
def combinedBound (N Q J T m small large : Nat) :=
  poolBound N small * blockBound N + poolBound N small * blockBound N +
  Series.count N Q J T m + poolBound N small * (poolBound N small *
    (bankBound N large * switchCount N Q J T m small large))

theorem pool_bound (I : Instance V) (A : V → Bool) (cfg : Scheme V) (pos : 0 ≤ lam) :
    (pool I A cfg lam).length ≤ poolBound I.vertices.length cfg.small :=
  Nat.succ_le_succ (catalog_size I A pos cfg.g cfg.base cfg.small)

theorem bank_bound (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    (bank I A cfg l r).length ≤ bankBound I.vertices.length cfg.large := by
  rw [bank,List.length_append]
  exact Nat.add_le_add (catalog_size I A lo ..) (catalog_size I A hi ..)

theorem endpoint_bound (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (pos : 0 ≤ lam) (limit : Rat) (n p₀ : Nat) (d : Layout V) :
    let lines := endpoints I A b cfg lam limit n p₀ d
    lines.length ≤ poolBound I.vertices.length cfg.small * blockBound I.vertices.length ∧
    ∀ e ∈ lines, e.credit ≤ value I (e.emit ++ [b.y]) := by
  refine ⟨Nat.le_trans (flat_bound (fun _ _ => (ordinary_size I A _ pos).1))
    (Nat.mul_le_mul_right _ (pool_bound I A cfg pos)),?_⟩
  intro e me
  obtain ⟨ts,_,h⟩ := List.mem_flatMap.mp me
  exact (ordinary_size I A (reroute b (endpoint I A lam limit n p₀ d ts)) pos).2 _ h

include c in
theorem combined_size (cfg : Scheme V) :
    let lines := combined I A b cfg l r η limit m n p₀ d₀
    lines.length ≤ combinedBound I.vertices.length d₀.units d₀.groups.length
      d₀.transitions.length m cfg.small cfg.large ∧
    ∀ e ∈ lines, e.credit ≤ value I (e.emit ++ [b.y]) := by
  let ms := runChanges I A b.x l r limit n p₀ d₀
  let H := runPaths I A r limit n p₀ d₀
  obtain ⟨lo,ord,hi⟩ := c.grid.sides
  have u := endpoint_bound I A b cfg lo limit n p₀ d₀
  have v := endpoint_bound I A b cfg hi limit n p₀ d₀
  have z := menu_size I A b lo ord η m ms H
  constructor
  · simp only [combined,List.length_append]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u.1 v.1) c.count) ?_
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (pool_bound I A cfg lo))
    intro ts mt
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (pool_bound I A cfg hi))
    intro vs mv
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (bank_bound I A cfg lo hi))
    exact fun _ mr => (switch_size c mt mv mr).1
  intro e me
  rcases List.mem_append.mp me with a | a
  · rcases List.mem_append.mp a with m | m
    · exact (List.mem_append.mp m).elim (u.2 e) (v.2 e)
    exact z.2 _ m
  obtain ⟨_,mt,h⟩ := List.mem_flatMap.mp a
  obtain ⟨_,mv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,mr,h⟩ := List.mem_flatMap.mp h
  exact (switch_size c mt mv mr).2 e h

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
