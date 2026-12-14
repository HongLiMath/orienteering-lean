import Orienteering.SeriesRoots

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


omit [DecidableEq V] in
theorem by_start (I : Instance V) (tr : Trail x y H) (m : onPath H h) :
    I.d x h ≤ total (metric I) H := by
  induction tr with
  | nil => simp [onPath] at m
  | @cons v x y es p ih =>
    rw [total]
    have pos := total_nonneg es (f := metric I) (fun e _ => I.nonneg _ _)
    obtain ⟨e,k,side⟩ := m
    rcases List.mem_cons.mp k with rfl | k
    · rcases side with rfl | rfl
      · simp only [I.diag,metric]
        exact Rat.add_nonneg (I.nonneg _ _) pos
      simp only [metric]; grind
    exact Rat.le_trans (I.triangle x v h)
      (Rat.add_le_add_left.mpr (ih ⟨e,k,side⟩))

def Neighborhood (I : Instance V) (base : V → Bool) (radius κ : Rat) (Z : Region V) :=
  ∀ x v, base x → I.d x v ≤ radius+κ → Z v

theorem ring_loop (v : ValidRing I A lam t g radius (2*rad) base r₀)
    (m : r₀.root ∈ anchors) (len : 2*g+4*t+2*radius+4*rad ≤ κ)
    (zone : Neighborhood I base radius κ Z) :
    Loop I A anchors Z κ (Window.closedTrip r₀) := by
  have p := v.left.2.1
  have q := v.right.2.1
  have tr : Trail r₀.root r₀.root r₀.arcs := closed_trail r₀.root p.path q.path
  have cap : total (metric I) r₀.arcs ≤ κ := by
    have h := (Close.bounds p q v.short).1
    exact Rat.le_trans h (by grind)
  have nn : 0 ≤ κ := Rat.le_trans
    (total_nonneg r₀.arcs (f := metric I) (fun e _ => I.nonneg _ _)) cap
  have inside (x) (le : I.d r₀.root x ≤ κ) : Z x := by
    apply zone _ _ p.start
    have start := v.short.attach
    have triangle := I.triangle r₀.left.trip.src r₀.root x
    rw [I.symm r₀.left.trip.src r₀.root] at triangle
    grind
  refine ⟨v.fixed,m,inside r₀.root (by rw [I.diag]; exact nn),rfl,tr,?_,cap⟩
  intro e me
  exact ⟨inside _ (Rat.le_trans (by_start I tr ⟨_,me,.inl rfl⟩) cap),
    inside _ (Rat.le_trans (by_start I tr ⟨_,me,.inr rfl⟩) cap)⟩

omit [DecidableEq V] in
theorem loops_eq (rs : List (Ring V)) : arcs (rs.map Window.closedTrip) = Reserve.walk rs := by
  rw [arcs,List.flatMap_map]
  rfl


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
