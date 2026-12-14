import Orienteering.BandRegionsCost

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
variable {g : Rat} {B K : Nat} {j : Group V}

structure Placement (I : Instance V) (A : V → Bool) (b : Plan V)
    (d : Layout V) (g t rad κ α β : Rat) (L R : Gap.Slot V → Rat)
    (anchors : List V) (walks : Group V → Pairs V) (n : Nat) : Prop where
  first : b.x = d.start
  last : b.y = d.last
  gaps : b.gaps = d.gaps
  fixed : A b.x
  pins : ∀ g ∈ b.gaps, A g.l ∧ A g.r
  expand : ∀ e, Gap.Realizable I b.allowed b.n e
  geo : ∃ p : V → Rat,
    (∀ ds, (∀ e ∈ ds, b.allowed e) → Gap.Geometry I [] ds p β L R b.gaps) ∧
    d.progress p + (I.d b.a b.y - I.d b.a b.x) - (p b.y - p b.x) ≤ d.width I b.a
  side : ∀ j ∈ d.groups, ∀ h ∈ b.gaps,
    (∀ x, around I (rad+t+κ) j x → h.low x) ∨ (∀ x, around I (rad+t+κ) j x → h.high x)
  links : ∀ e ∈ d.transitions,
    Cuts.Together I A t e.1 e.2 ∧ ∀ h ∈ b.gaps, ¬ Gap.usable h e
  samples : Samples I A d t rad (rad+t+κ) anchors
  apart : Batch.Disjoint d.groups
  skip : ∀ j ∈ d.groups, ∀ v ∈ anchors, ¬ j.zone.vet v
  fits : Fits I A anchors b.a d
  loc : ∀ j ∈ d.groups, Local I A anchors κ α j
  comp : Batch.applies d.groups walks n
  margin : Batch.Margin I d.groups walks anchors (2*g)

variable (pl : Placement I A b d₀ g t rad κ α β L R anchors walks n)

include pl in
theorem Placement.free (mem : Z ∈ areas I d₀ (rad+t+κ)) (h : Gap.Slot V) (mh : h ∈ b.gaps)
    (x y : V) (hx : Z x) (hy : Z y) : ¬Gap.usable h (x,y) := by
  rcases area_cases mem with rfl | ⟨j,m,rfl⟩
  · contradiction
  rcases pl.side j m h mh with p|p <;> simp [Gap.usable,p x hx,p y hy]

include pl in
theorem Placement.early (nn : 0 ≤ rad+t+κ) (e : V × V) (ok : d₀.possible e) :
    Cuts.Together I A t e.1 e.2 ∧ ∀ h ∈ b.gaps, ¬Gap.usable h e := by
  rcases ok with m | ⟨j,m,k⟩
  · exact pl.links e m
  have mem : around I (rad+t+κ) j ∈ areas I d₀ (rad+t+κ) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp k
  have u : around I (rad+t+κ) j e.1 := ⟨_,l,by rw [I.diag]; exact nn⟩
  have v : around I (rad+t+κ) j e.2 := ⟨_,r,by rw [I.diag]; exact nn⟩
  exact ⟨pl.samples.common mem _ _ u v,fun h mh => pl.free mem h mh _ _ u v⟩

include pl in
theorem Placement.data (tp : 0 ≤ t) (rp : 0 ≤ rad) (kp : 0 ≤ κ) (pp : 0 < p₀)
    (here : job I A ∈ js) (mesh : 0 ≤ η) (le : limit ≤ (m:Rat)*η)
    (diam : ∀ z, I.d b.x z ≤ limit)
    (l r : Rat) (pair : Consecutive (grid js limit η m) l r) :
    Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks := by
  have u := pl.early (by grind)
  exact ⟨⟨here,pair,pl.fixed,mesh,le,diam⟩,tp,pp,kp,
    ⟨pl.first,pl.last,pl.gaps,pl.fixed,pl.pins,pl.expand,pl.geo,
      fun h mh e ok => (u e ok).2 h mh,
      fun e ok => (u e ok).1.merged (grid_price js limit η m _ _ pair) tp⟩,
    pl.apart,pl.skip,pl.fits,pl.loc,pl.comp⟩

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
