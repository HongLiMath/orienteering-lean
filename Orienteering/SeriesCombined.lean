import Orienteering.SeriesSide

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


variable {lines : List (DP.Arc V)}

/-- The input describes a layout and a pair of multipliers. This
enumeration never tests which branch the comparison path uses. -/
def endpoints (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V) (lam limit : Rat)
    (n p₀ : Nat) (d : Layout V) :=
  (pool I A cfg lam).flatMap fun ts =>
    ordinaryList I A (reroute b (endpoint I A lam limit n p₀ d ts)) lam

def extensions (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) :=
  (pool I A cfg l).flatMap fun ts => (pool I A cfg r).flatMap fun vs =>
    (bank I A cfg l r).flatMap fun rs => withLoops I A b l r η limit m n p₀ d ts vs rs

def combined (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) :=
  endpoints I A b cfg l limit n p₀ d ++ endpoints I A b cfg r limit n p₀ d ++
    candidates I A b l r η limit m n p₀ d ++ extensions I A b cfg l r η limit m n p₀ d

def jointSlot (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (m n p₀ : Nat) (d : Layout V) (ts vs : List (Trip V))
    (p p' : V → Bool) (zs : List V) (res : Rat) : DP.Slot V :=
  ⟨reward I b.x b.y zs,baseline I b zs + res,
    outputAt I A (reroute b (endpoint I A l limit n p₀ d ts)) l p,
    outputAt I A (reroute b (endpoint I A r limit n p₀ d vs)) r p',
    combined I A b cfg l r η limit m n p₀ d⟩

theorem contain (left : oldLoops ∈ pool I A cfg l) (right : newLoops ∈ pool I A cfg r)
    (sub : lines ⊆ candidates I A b l r η limit m n p₀ d₀ ++
      extensions I A b cfg l r η limit m n p₀ d₀)
    (h : DP.Menu (4*l) ε (makeSlot I A b l r (endpoint I A l limit n p₀ d₀ oldLoops)
      (endpoint I A r limit n p₀ d₀ newLoops) p p' zs res lines)) :
    DP.Menu (4*l) ε (jointSlot I A b cfg l r η limit m n p₀ d₀ oldLoops newLoops p p' zs res) := by
  have all : bothEnds I A b l r (endpoint I A l limit n p₀ d₀ oldLoops)
      (endpoint I A r limit n p₀ d₀ newLoops) lines ⊆
      combined I A b cfg l r η limit m n p₀ d₀ := by
    intro e me
    rw [combined,List.append_assoc _ (candidates ..)]
    apply List.mem_append.mpr
    rcases List.mem_append.mp me with mem | mem
    · left
      apply List.mem_append.mpr
      rcases List.mem_append.mp mem with a | a
      · exact .inl (List.mem_flatMap.mpr ⟨_,left,a⟩)
      exact .inr (List.mem_flatMap.mpr ⟨_,right,a⟩)
    exact .inr (sub mem)
  exact ⟨all h.left,all h.right,h.low,h.high,h.nonneg,raise_price h.bridge all rfl Rat.le_refl⟩

theorem in_extensions (left : oldLoops ∈ pool I A cfg l) (right : newLoops ∈ pool I A cfg r)
    (mem : rings ∈ bank I A cfg l r) :
    withLoops I A b l r η limit m n p₀ d₀ oldLoops newLoops rings ⊆
      extensions I A b cfg l r η limit m n p₀ d₀ := fun _ me =>
  List.mem_flatMap.mpr ⟨_,left,List.mem_flatMap.mpr ⟨_,right,List.mem_flatMap.mpr ⟨_,mem,me⟩⟩⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
