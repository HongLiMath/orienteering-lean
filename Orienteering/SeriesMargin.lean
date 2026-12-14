import Orienteering.SeriesCount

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

variable {cash : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


def allowanceAt (I : Instance V) (d : Layout V) (Z : List V) (K p₀ : Nat)
    (η limit t : Rat) :=
  2*(((Z.length + K : Nat) : Rat)*t) + precision I d.groups η limit p₀

include c in
theorem Data.inside (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (Z : List V) (margin : Batch.Margin I d₀.groups walks Z ρ) (K : Nat) :
    Batch.Many I (run I A l).periods d₀.groups walks Z ρ K ∨
    referenceCost I A l η limit d₀ p₀ walks ≤
      Prune.Path.inside I.d (I.vertices.flatMap us) es + allowanceAt I d₀ Z K p₀ η limit t := by
  have merged (j) (m : j ∈ d₀.groups) (e) (k : e ∈ walks j) :=
    c.ready.merged e (.inr ⟨j,m,(c.comp j m).2 e k⟩)
  rcases Batch.price_or_pack c.grid.sides.1 c.pos merged margin K with low | many
  · have h := (record I A c.grid.sides.1).1
    have inner := Batch.interior_le h part
    rw [interior_price h lo es] at inner
    right
    unfold referenceCost allowanceAt
    grind
  exact .inl many

include c in
theorem Data.crossing (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (Z : List V) (margin : Batch.Margin I d₀.groups walks Z ρ) (K : Nat)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : candidates I A b l r η limit m n p₀ d₀ ⊆ slot.menu) :
    let H := runPaths I A l limit n p₀ d₀
    let H' := runPaths I A r limit n p₀ d₀
    let reserve := Prune.Path.inside I.d (I.vertices.flatMap us) es + allowanceAt I d₀ Z K p₀ η limit t
    Batch.Many I (run I A l).periods d₀.groups walks Z ρ K ∨
    Bridge slot (4*l) (estimate b I A l r η t us ws zs L R d₀ reserve α κ H'.length)
      (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  rcases c.inside part lo Z margin K with many | bound
  · exact .inl many
  exact .inr (c.bridge (Rat.le_trans c.bound bound) lo hi incl listed left right target base items)


end Series

end Restricted

end Orienteering.Growth.Completion
