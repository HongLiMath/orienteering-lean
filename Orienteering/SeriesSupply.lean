import Orienteering.SeriesLocation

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

open Discount.Reserve
variable {g rad radius : Rat} {base : V → Bool} {points : List V}
  {r₀ : Ring V} {rs₀ : List (Ring V)}


def catalogAt (I : Instance V) (A : V → Bool) (lam g : Rat) (base : V → Bool) (n : Nat) :=
  (Reserve.menu I A lam g base n).map (List.map Window.closedTrip)

theorem catalog_size (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam)
    (g : Rat) (base : V → Bool) (n : Nat) :
    (catalogAt I A lam g base n).length ≤ (Reserve.choices I.vertices.length)^n := by
  rw [catalogAt,List.length_map]
  exact Reserve.menu_size I A pos g base n

theorem rings_paid (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (v : ValidRings I A lam t g radius (2*rad) base rs₀)
    (avoid : avoidMarks anchors (run I A lam).periods rs₀) :
    (rs₀.length : Rat)*(2*g - 2*radius - 4*rad) ≤
      saving I (run I A lam).periods anchors (arcs (rs₀.map Window.closedTrip)) := by
  let cs := Reserve.earned (run I A lam).periods (allSides rs₀)
  have exc : Exceptions (sample I A lam t) anchors [] cs := by
    rintro b m ⟨x,mx,hx⟩
    exact False.elim ((avoid b m).2 x mx hx)
  have paid := refund_le (H := Reserve.walk rs₀) pos tp (cs := cs) List.filter_sublist
    (fun b m => (avoid b m).1) exc
  have lower := v.saving pos
  unfold cs at paid
  rw [List.length_nil,show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul] at paid
  rw [loops_eq,saving]
  grind

theorem many_supply (fixed : A a) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (u : Sites I (marks A anchors) base g t radius rad points)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (marked : Marked jobs walks base)
    (many : Batch.Many I (run I A lam).periods jobs walks anchors (2*g)
      (points.length*points.length + 2*n))
    (nn : 0 ≤ κ) (len : 2*g+4*t+2*radius+4*rad ≤ κ)
    (zone : Neighborhood I base radius κ Z)
    (enough : 2*τ + 2*δ ≤ (n : Rat)*(2*g - 2*radius - 4*rad)) :
    ∃ ts ∈ catalogAt I A lam g base n, ts.length = n ∧
      Supply I A (run I A lam).periods anchors Z a κ τ δ ts := by
  obtain ⟨rs,m,size,valid,roots,avoid⟩ := many_roots fixed pos tp gp u merged marked many
  refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,by rw [List.length_map,size],fixed,nn,?_,?_⟩
  · intro z mz
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mz
    exact ring_loop (valid.valid r mr) (roots r mr) len zone
  have low := rings_paid pos tp valid avoid
  rw [size] at low
  exact Rat.le_trans enough low


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
