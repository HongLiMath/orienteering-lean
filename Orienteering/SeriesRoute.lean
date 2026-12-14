import Orienteering.SeriesDetach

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


def endpoint (I : Instance V) (A : V → Bool) (lam limit : Rat) (n p₀ : Nat)
    (d : Layout V) (ts : List (Trip V)) :=
  runPaths I A lam limit n p₀ d ++ arcs ts

def sequence (I : Instance V) (A : V → Bool) (x : V) (l r limit : Rat)
    (n p₀ : Nat) (d : Layout V) (oldLoops newLoops : List (Trip V)) :=
  put (runPaths I A l limit n p₀ d) oldLoops ++ runChanges I A x l r limit n p₀ d ++
    put (runPaths I A r limit n p₀ d) newLoops

structure Small (I : Instance V) (A : V → Bool) (b : Plan V) (q : State V)
    (anchors : List V) (κ : Rat) (d : Layout V) (η limit : Rat) (p₀ : Nat)
    (δ : Rat) (ts : List (Trip V)) : Prop where
  located : ∃ Z, Admissible b q Z ∧ ∀ t ∈ ts, Loop I A anchors Z κ t
  size : directCost I d η limit 0 p₀ + (ts.length : Rat)*κ ≤ δ

omit [DecidableEq V] in
theorem Small.nil (A : V → Bool) (b : Plan V) (q : State V) (anchors : List V) (κ : Rat)
    (le : directCost I d₀ η limit 0 p₀ ≤ δ) :
    Small I A b q anchors κ d₀ η limit p₀ δ [] := by
  refine ⟨⟨(fun _ => False),⟨by simp,by simp⟩,by simp⟩,?_⟩
  change directCost I d₀ η limit 0 p₀ + 0*κ ≤ δ
  grind

include c in
theorem passage (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (before : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ oldLoops)
    (after : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ newLoops) :
    let f := run I A l
    let P := Eligible I A b (sample I A l t) anchors β (d₀.width I b.a) L R f.periods δ
    let H := endpoint I A l limit n p₀ d₀ oldLoops
    let H' := endpoint I A r limit n p₀ d₀ newLoops
    let ms := sequence I A b.x l r limit n p₀ d₀ oldLoops newLoops
    P H ∧ P H' ∧ Through (Both I A κ P) ms H H' := by
  let f := run I A l
  let good := Eligible I A b (sample I A l t) anchors β (d₀.width I b.a) L R f.periods δ
  have h := (record I A c.grid.sides.1).1
  obtain ⟨u,v,steps⟩ := (c.direct pn).construct
  have side {ts : List (Trip V)} (p : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ ts)
      {H} (d : Placed I A anchors b.a f.periods (pricesAt I A l r η p₀ Group.qs) 0 d₀ H) :
      good (H ++ arcs ts) ∧ Through (Both I A κ good) (put H ts) H (H ++ arcs ts) := by
    obtain ⟨Z,zone,all⟩ := p.located
    exact remove_spec h c.nonneg zone all ⟨d.ready c.ready,c.affordable d⟩ p.size
  have eligible {H} (d : Placed I A anchors b.a f.periods
      (pricesAt I A l r η p₀ Group.qs) α d₀ H) : good H :=
    Eligible.raise ⟨d.ready c.ready,c.affordable d⟩ le
  have l₀ := side before u
  have r₀ := side after v
  have mid := steps.map (Q := Both I A κ good) (ns := runChanges I A b.x l r limit n p₀ d₀)
    id (fun _ _ m d => ⟨m,d.1,eligible d.2.1,eligible d.2.2⟩)
  exact ⟨l₀.1,r₀.1,(l₀.2.rev.append mid).append r₀.2⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
