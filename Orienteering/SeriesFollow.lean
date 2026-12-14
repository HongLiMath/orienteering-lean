import Orienteering.SeriesToggle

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

variable (hist : History I A lam fs s) (stock : Supply I A fs anchors Z a κ τ δ rings)


def augment (rings : List (Trip V)) (ms : Moves V) : Moves V :=
  ms.flatMap fun m => handoff rings m.1 m.2

omit [DecidableEq V] in
theorem augment_size (rings : List (Trip V)) (ms : Moves V) :
    (augment rings ms).length ≤
      ms.length * (2 + 2^rings.length*((arcs rings).length + rings.length + 1)) := by
  apply flat_bound
  intro e _
  have h := build_size e.2 rings
  simp only [handoff,List.length_cons]
  omega

/- At each original state one may retain the state or include
the whole supply. A single insertion costs at most κ. Changing
the choice after the insertion costs at most one more κ. -/
include hist stock in
theorem Supply.follow (afford : ∀ H, P H → Affordable I A fs anchors δ H)
    (p : Through (Both I A κ P) ms H H') :
    Through (Both I A κ (Extended I A anchors Z fs (τ-κ-κ) P))
      (augment rings ms) (select I fs anchors τ rings H) (select I fs anchors τ rings H') := by
  induction p with
  | stay => exact .stay _
  | @step h k m d =>
    exact (stock.one hist afford d).mono
      (fun _ w => List.mem_flatMap.mpr ⟨(h,k),m,w⟩)
  | rev _ ih => exact ih.rev
  | trans _ _ l r => exact l.trans r


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
