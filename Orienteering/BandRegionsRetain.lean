import Orienteering.BandRegionsPick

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

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

namespace Regions
variable {g : Rat} {base : V → Bool} {r₀ : Ring V} {rs₀ ls₀ : List (Ring V)}
  {areas : List (Region V)} {sites : List V}

omit [DecidableEq V] in
theorem sides (sub : ls₀.Sublist rs₀) : (allSides ls₀).Sublist (allSides rs₀) := by
  unfold allSides
  induction sub with
  | slnil => exact .slnil
  | cons v _ ih => rw [List.flatMap_cons]; exact List.sublist_append_of_sublist_right ih
  | cons₂ v _ ih => rw [List.flatMap_cons,List.flatMap_cons]; exact ih.append_left _

theorem retain (pos : 0 ≤ lam)
    (valid : ValidRings I A lam t g radius (2*rad) base rs₀)
    (avoid : avoidMarks anchors (run I A lam).periods rs₀)
    (sub : ls₀.Sublist rs₀) (size : ls₀.length = n) :
    ls₀ ∈ Reserve.menu I A lam g base n ∧
    ValidRings I A lam t g radius (2*rad) base ls₀ ∧
    avoidMarks anchors (run I A lam).periods ls₀ := by
  have ok : ValidRings I A lam t g radius (2*rad) base ls₀ :=
    ⟨fun _ m => valid.valid _ (sub.subset m),valid.apart.sublist (sides sub)⟩
  refine ⟨system_mem size ?_,ok,?_⟩
  · intro r m
    have v := ok.valid r m
    exact List.mem_flatMap.mpr ⟨r.root,I.complete _,List.mem_flatMap.mpr
      ⟨r.left,v.left.2.2,List.mem_map.mpr ⟨r.right,v.right.2.2,rfl⟩⟩⟩
  intro b m
  refine ⟨(ok.claimed pos m).1,?_⟩
  apply (avoid b _).2
  obtain ⟨mem,h⟩ := List.mem_filter.mp m
  obtain ⟨j,mj,k⟩ := List.any_eq_true.mp h
  exact List.mem_filter.mpr ⟨mem,List.any_eq_true.mpr ⟨j,(sides sub).subset mj,k⟩⟩

theorem ring_loop (v : ValidRing I A lam t g radius (2*rad) base r₀)
    (m : r₀.root ∈ anchors) (len : 2*g+4*t+2*radius+4*rad ≤ κ)
    (zone : ∀ x, I.d r₀.left.trip.src x ≤ radius + κ → Z x) :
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
    apply zone x
    have start := v.short.attach
    have triangle := I.triangle r₀.left.trip.src r₀.root x
    rw [I.symm r₀.left.trip.src r₀.root] at triangle
    grind
  refine ⟨v.fixed,m,inside r₀.root (by rw [I.diag]; exact nn),rfl,tr,?_,cap⟩
  intro e me
  exact ⟨inside _ (Rat.le_trans (by_start I tr ⟨_,me,.inl rfl⟩) cap),
    inside _ (Rat.le_trans (by_start I tr ⟨_,me,.inr rfl⟩) cap)⟩


end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
