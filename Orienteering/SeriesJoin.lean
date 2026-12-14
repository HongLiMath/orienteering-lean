import Orienteering.SeriesReserve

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

variable (bk : Backup I A b l r η limit t m js anchors β W L R a Z κ τ δ rings P)


def options (I : Instance V) (A : V → Bool) (b : Plan V) (l r η : Rat)
    (m : Nat) (rings : List (Trip V)) (ms : Moves V) (H' : Pairs V) :=
  menu I A b l r η m (augment rings ms) H'

theorem options_size (I : Instance V) (A : V → Bool) (b : Plan V)
    (lo : 0 ≤ l) (ord : l ≤ r) (η : Rat) (m : Nat) (rings : List (Trip V))
    (ms : Moves V) (H' : Pairs V) :
    let k := 2 + 2^rings.length*((arcs rings).length + rings.length + 1)
    (options I A b l r η m rings ms H').length ≤ ms.length*k*cap I.vertices.length +
      tableBound I.vertices.length H'.length m ∧
    ∀ e ∈ options I A b l r η m rings ms H', e.credit ≤ value I (e.emit ++ [b.y]) := by
  have z := menu_size I A b lo ord η m (augment rings ms) H'
  exact ⟨Nat.le_trans z.1 (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (augment_size rings ms)) _),z.2⟩

include bk in
theorem Backup.bridge (moves : Through (Both I A κ P) ms H H')
    (last : P H') (start : τ ≤ saving I (run I A l).periods anchors H)
    (finish : τ ≤ saving I (run I A l).periods anchors H')
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : options I A b l r η m rings ms H' ⊆ slot.menu) :
    Bridge slot (4*l) (cost b I A l r η t us ws zs L R W τ κ H'.length)
      (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  have steps := bk.stock.between (record I A bk.grid.sides.1).1 bk.low moves start finish
  have ok := bk.ready _ last
  have a₀ : Pair I A (reroute b H') l r η limit t m js us ws anchors zs β W L R :=
    ⟨bk.grid,lo,hi,bk.pos,ok.merged,ok.paths,ok.suit.priced,incl⟩
  exact Series.bridge a₀ (steps.map id fun _ _ m u => ⟨m,bk.change u us ws zs H'.length⟩)
    (bk.fixed last finish us ws zs) listed left right target base items


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
