import Orienteering.SeriesDirect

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


structure Eligible (I : Instance V) (A : V → Bool) (b : Plan V) (q : State V)
    (anchors : List V) (β W : Rat) (L R : Gap.Slot V → Rat) (fs : List (Frame V))
    (δ : Rat) (H : Pairs V) : Prop where
  ready : Ready I A b q anchors β W L R H
  low : Affordable I A fs anchors δ H

theorem Eligible.raise (u : Eligible I A b q anchors β W L R fs δ H) (le : δ ≤ α) :
    Eligible I A b q anchors β W L R fs α H :=
  ⟨u.ready,u.low.1,Rat.le_trans u.low.2 le⟩

theorem Eligible.add (u : Eligible I A b q anchors β W L R fs δ H)
    (h : History I A lam fs s) (p : Admissible b q Z)
    (w : Short I A anchors Z κ K) :
    Eligible I A b q anchors β W L R fs (δ+κ) (H ++ K) := by
  refine ⟨w.1.ready p u.ready,u.low.1.join w.1.paths,?_⟩
  have more := gain_mono h (H := H) (K := H ++ K)
    (fun _ m => List.mem_append.mpr (.inl m)) anchors
  rw [total_append]
  have := w.2
  have := u.low.2
  grind

/-- Ordinary walks may already contain a shorter list of loops.
During their removal we pay for at most the length bound on that
list. The large supply is used separately. -/
theorem remove_spec (h : History I A lam fs s) (nn : 0 ≤ κ) (p : Admissible b q Z)
    (all : ∀ z ∈ rings, Loop I A anchors Z κ z)
    (u : Eligible I A b q anchors β W L R fs δ H)
    (le : δ + (rings.length : Rat)*κ ≤ α) :
    Eligible I A b q anchors β W L R fs α (H ++ arcs rings) ∧
    Through (Both I A κ (Eligible I A b q anchors β W L R fs α)) (put H rings) H (H ++ arcs rings) := by
  induction rings generalizing H δ with
  | nil =>
    change δ+0*κ ≤ α at le
    rw [show arcs ([] : List (Trip V)) = [] from rfl,List.append_nil]
    exact ⟨u.raise (by grind),.stay _⟩
  | cons z ts ih =>
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp all
    rw [List.length_cons,Rat.natCast_add] at le
    have one : δ + κ ≤ α := by
      have := Rat.mul_nonneg (show 0 ≤ (ts.length : Rat) from Rat.natCast_nonneg) nn
      grind
    have next := u.add h p (K := z.arcs) ⟨v.piece.extra v.fixed v.mem,v.piece.size⟩
    have tail := ih w next (by grind)
    have eq : H ++ arcs (z::ts) = (H ++ z.arcs) ++ arcs ts := by simp [arcs]
    rw [eq,put]
    refine ⟨tail.1,?_⟩
    have first : Through (Both I A κ (Eligible I A b q anchors β W L R fs α))
        (lifted (H ++ ·) (attach z)) (H ++ []) (H ++ z.arcs) :=
      (attach_spec v nn).lifted _ (fun _ _ b =>
        ⟨b.1.left _,(u.add h p b.2.1).raise one,(u.add h p b.2.2).raise one⟩)
    rw [List.append_nil] at first
    exact first.append tail.2


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
