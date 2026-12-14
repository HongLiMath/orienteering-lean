import Orienteering.SeriesJoin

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


def marks (A : V → Bool) (anchors : List V) (v : V) := A v && decide (v ∈ anchors)

def reattach (I : Instance V) (A : V → Bool) (anchors : List V) (radius : Rat) (r : Ring V) :=
  {r with root := Reserve.attach I (marks A anchors) radius r.left.trip.src}

theorem roots_only (u : Sites I (marks A anchors) base g t radius rad points)
    (v : ValidRing I A lam t g radius δ base r₀) :
    let r := reattach I A anchors radius r₀
    ValidRing I A lam t g radius δ base r ∧ r.root ∈ anchors := by
  obtain ⟨ma,len⟩ := u.attach_spec v.left.2.1.start
  obtain ⟨fixed,inA⟩ := Bool.and_eq_true _ _ |>.mp ma
  exact ⟨⟨fixed,v.left,v.right,len,v.short.first,v.short.last⟩,of_decide_eq_true inA⟩

theorem keep_sides (I : Instance V) (A : V → Bool) (anchors : List V) (radius : Rat)
    (rs₀ : List (Ring V)) :
    allSides (rs₀.map (reattach I A anchors radius)) = allSides rs₀ := by
  rw [allSides,List.flatMap_map]
  rfl

/-- Cover the starting vertices by a designated set of permanent
representatives. Moving the attachment preserves all paid tree paths
and keeps the new walk in the original catalog. -/
theorem many_roots (fixed : A a) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (u : Sites I (marks A anchors) base g t radius rad points)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (marked : Marked jobs walks base)
    (many : Batch.Many I (run I A lam).periods jobs walks anchors (2*g)
      (points.length*points.length + 2*n)) :
    ∃ rs ∈ Reserve.menu I A lam g base n, rs.length = n ∧
      ValidRings I A lam t g radius (2*rad) base rs ∧
      (∀ r ∈ rs, r.root ∈ anchors) ∧ avoidMarks anchors (run I A lam).periods rs := by
  have old : Sites I A base g t radius rad points := by
    refine ⟨u.near,?_⟩
    intro v mv
    obtain ⟨y,k,d⟩ := u.root v mv
    exact ⟨y,(Bool.and_eq_true _ _ |>.mp k).1,d⟩
  obtain ⟨rs,_,len,valid,avoid⟩ := from_many fixed pos tp gp old merged marked many
  let fresh := rs.map (reattach I A anchors radius)
  have size : fresh.length = n := by simp [fresh,len]
  have all : ∀ r ∈ fresh, ValidRing I A lam t g radius (2*rad) base r ∧ r.root ∈ anchors := by
    intro r mr
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp mr
    exact roots_only u (valid.valid b m)
  have ok : ValidRings I A lam t g radius (2*rad) base fresh :=
    ⟨fun _ m => (all _ m).1,by rw [show allSides fresh = _ from keep_sides ..]; exact valid.apart⟩
  refine ⟨fresh,system_mem size ?_,size,ok,fun _ m => (all _ m).2,?_⟩
  · intro r m
    have v := ok.valid r m
    exact List.mem_flatMap.mpr ⟨r.root,I.complete _,List.mem_flatMap.mpr
      ⟨r.left,v.left.2.2,List.mem_map.mpr ⟨r.right,v.right.2.2,rfl⟩⟩⟩
  intro b m
  refine ⟨(ok.claimed pos m).1,?_⟩
  rw [show allSides fresh = _ from keep_sides ..] at m
  exact (avoid _ m).2


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
