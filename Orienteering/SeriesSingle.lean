import Orienteering.SeriesPairReserve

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

open Addition
variable {lines : List (DP.Arc V)} {p' : V → Bool} {res : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


def ownBill (I : Instance V) (fs : List (Frame V)) (p₀ : Nat)
    (walks : Group V → Pairs V) (j : Group V) :=
  objective (metric I) (Batch.table I fs j) 1 (walks j) + toll I fs p₀ j

include c in
theorem Data.single (pos : 0 ≤ lam) :
    let fs := (run I A lam).periods
    Placed I A anchors b.a fs (ownBill I fs p₀ walks) 0 d₀ (runPaths I A lam limit n p₀ d₀) := by
  let fs := (run I A lam).periods
  apply c.fits.endpoints (record I A pos).1
  intro j h
  exact (c.loc j h).finish (amount := ownBill I fs p₀ walks)
    (under_own c.grid.fixed pos c.grid.diam c.pp (c.comp j h).1 (c.comp j h).2)

include c in
theorem Data.tolls (pos : 0 ≤ lam) :
    total (toll I (run I A lam).periods p₀) d₀.groups ≤ precision I d₀.groups η limit p₀ := by
  let fs := (run I A lam).periods
  have u : total (toll I fs p₀) d₀.groups ≤ (I.vertices.length : Rat)*limit/(p₀ : Rat) :=
    Rat.le_trans (Batch.batch_error I fs c.sep p₀ c.pp)
      (Batch.error_bound (record I A pos).1 c.grid.fixed c.grid.diam c.pp)
  have v : 0 ≤ total (toll I fs p₀) d₀.groups :=
    total_nonneg _ (fun j _ => toll_pos I fs c.pp j)
  have w := Rat.mul_nonneg (show (0:Rat) ≤ (d₀.groups.length : Rat) from Rat.natCast_nonneg)
    (Rat.mul_nonneg (show (0:Rat) ≤ 8 by decide) (error_pos I.vertices.length c.grid.mesh))
  unfold precision
  grind

include c in
theorem Data.single_cost (pos : 0 ≤ lam) :
    total (ownBill I (run I A lam).periods p₀ walks) d₀.groups ≤
      referenceCost I A lam η limit d₀ p₀ walks := by
  have h := c.tolls pos
  have le := Batch.compare_total I (run I A lam).periods d₀.groups walks
  unfold ownBill
  rw [Prune.Path.add_sum]
  dsimp only [referenceCost,Batch.missed]
  grind

include c in
theorem Data.single_saving (pos : 0 ≤ lam)
    (paid : referenceCost I A lam η limit d₀ p₀ walks ≤ err) :
    d₀.width I b.a - movement I d₀ err ≤
      Loops.saving I (run I A lam).periods anchors (runPaths I A lam limit n p₀ d₀) := by
  have := (c.single pos).movement (record I A pos).1 c.sep c.skip
    (Rat.le_trans (c.single_cost pos) paid)
  unfold Loops.saving
  grind

include c in
theorem Data.single_direct (pos : 0 ≤ lam) (pn : 1 ≤ n) :
    let fs := (run I A lam).periods
    Loops.Affordable I A fs anchors (directCost I d₀ η limit 0 p₀)
      (runPaths I A lam limit n p₀ d₀) := by
  let fs := (run I A lam).periods
  let H := runPaths I A lam limit n p₀ d₀
  have z := (c.direct pn).single pos
  obtain ⟨K,u,eq⟩ := z.panel
  have low := u.bound (H' := H) (record I A pos).1 c.sep c.skip
    (fun _ m => eq.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  have e := perm_total eq (metric I)
  rw [total_append] at e
  have le : total (fun j => objective (metric I) (Batch.table I fs j) 1 j.qs) d₀.groups ≤
      total (fun j : Group V => total (metric I) j.qs) d₀.groups :=
    Prune.Path.compare_sum _ _ _ (fun _ _ => original_price ..)
  unfold ownBill at low
  rw [Prune.Path.add_sum] at low
  rw [← total_flat] at le
  have := c.tolls pos
  exact ⟨z.paths,by unfold directCost; grind⟩

end Series

end Restricted

end Orienteering.Growth.Completion
