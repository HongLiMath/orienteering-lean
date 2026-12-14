import Orienteering.SeriesCatalog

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


def ringEdges (N k : Nat) := k*(2*N+4)
def height (N Q T small : Nat) := Q*N + T + ringEdges N small
def changes (N Q J small : Nat) := ringEdges N small + small + (2*(Q*N)+2*Q+J) +
  (ringEdges N small + small)
def ratio (N large : Nat) := 2 + 2^large * (ringEdges N large + large + 1)
def switchCount (N Q J T m small large : Nat) :=
  changes N Q J small * ratio N large * cap N + tableBound N (height N Q T small) m

theorem pool_length (h : ts ∈ pool I A cfg lam) :
    ts.length ≤ cfg.small ∧ (arcs ts).length ≤ ringEdges I.vertices.length cfg.small := by
  rcases List.mem_cons.mp h with rfl | m
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  exact ⟨Nat.le_of_eq (catalog_length m).1,(catalog_length m).2⟩

theorem bank_length (h : rings ∈ bank I A cfg l r) :
    rings.length = cfg.large ∧ (arcs rings).length ≤ ringEdges I.vertices.length cfg.large :=
  (List.mem_append.mp h).elim (fun x => catalog_length x) (fun x => catalog_length x)

include c in
theorem height_bound (right : newLoops ∈ pool I A cfg r) :
    (endpoint I A r limit n p₀ d₀ newLoops).length ≤
      height I.vertices.length d₀.units d₀.transitions.length cfg.small := by
  rw [endpoint,List.length_append]
  exact Nat.add_le_add c.sizes.2.1 (pool_length right).2

include c in
theorem changes_bound (left : oldLoops ∈ pool I A cfg l) (right : newLoops ∈ pool I A cfg r) :
    (sequence I A b.x l r limit n p₀ d₀ oldLoops newLoops).length ≤
      changes I.vertices.length d₀.units d₀.groups.length cfg.small := by
  simp only [sequence,List.length_append]
  have lp := pool_length left
  have rp := pool_length right
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (put_size ..)
    (Nat.add_le_add lp.2 lp.1)) c.sizes.2.2)
    (Nat.le_trans (put_size ..) (Nat.add_le_add rp.2 rp.1))

include c in
theorem switch_size (left : oldLoops ∈ pool I A cfg l) (right : newLoops ∈ pool I A cfg r)
    (mem : rings ∈ bank I A cfg l r) :
    let lines := withLoops I A b l r η limit m n p₀ d₀ oldLoops newLoops rings
    lines.length ≤ switchCount I.vertices.length d₀.units d₀.groups.length
      d₀.transitions.length m cfg.small cfg.large ∧
    ∀ e ∈ lines, e.credit ≤ value I (e.emit ++ [b.y]) := by
  let ms := sequence I A b.x l r limit n p₀ d₀ oldLoops newLoops
  let H := endpoint I A r limit n p₀ d₀ newLoops
  obtain ⟨sz,safe⟩ := options_size I A b c.grid.sides.1 c.grid.sides.2.1 η m rings ms H
  obtain ⟨eq,arcs⟩ := bank_length mem
  rw [eq] at sz
  have fac := Nat.add_le_add_left (Nat.mul_le_mul_left (2^cfg.large)
    (Nat.add_le_add_right (Nat.add_le_add_right arcs cfg.large) 1)) 2
  exact ⟨Nat.le_trans sz (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (changes_bound c left right) fac))
    (table_mono (height_bound c right) _ _)),safe⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
