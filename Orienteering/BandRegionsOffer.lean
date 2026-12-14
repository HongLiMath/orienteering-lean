import Orienteering.BandRegionsBudget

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
/-- The per-interval cost and the one surcharge for the entire strip
are kept separate. The ordinary choices agree at shared multipliers. -/
def Offer (I : Instance V) (b : Plan V) (lines : List (DP.Arc V)) (zs : List V)
    (rates : List Rat) (last ordinary extra : Rat) :=
  (∃ pick, Coherent rates last extra
      (⟨reward I b.x b.y zs,baseline I b zs + ordinary,lines,pick⟩ : Column V)) ∧
    ∀ e ∈ lines, e.credit ≤ value I (e.emit ++ [b.y])

variable {labels : List (Region V)}

theorem offer (ok : ∀ l r, Consecutive (grid js limit η m) l r →
    Interval I A b cfg l r η limit t κ α δ β ε m n p₀ js anchors points zs es d₀ L R walks labels)
    (le : regular I b cfg anchors points d₀ L R η limit t p₀ ≤ W) :
    Offer I b (whole I A b cfg η limit m n p₀ js d₀) zs (grid js limit η m) (top limit js) W ε := by
  obtain ⟨pick,coh⟩ := column ok
  refine ⟨⟨pick,?_,coh.2⟩,(whole_size ok).2⟩
  intro l r pair
  have pr := coh.1 l r pair
  refine ⟨pr.left,pr.right,?_,?_,pr.nonneg,raise_price pr.bridge (List.Subset.refl _) rfl ?_⟩
  · have cost := pr.low
    simp only [Column.atPair] at cost ⊢
    grind
  · have cost := pr.high
    simp only [Column.atPair] at cost ⊢
    grind
  simp only [Column.atPair]
  grind

variable {g : Rat} {B K : Nat} {j : Group V}

variable (pl : Placement I A b d₀ g t rad κ α β L R anchors walks n)
variable {M : Nat} {coreTasks : List Job}
open Carve.Precision
include pl in
theorem Placement.offer
    (positive : 1 ≤ n) (gp : 0 < g) (tp : 0 ≤ t) (rp : 0 ≤ rad)
    (ap : 0 < α) (ratio : κ = (K:Rat)*g) (width : κ ≤ α)
    (edge : 2*g+4*t+2*(rad+t)+4*(rad+t) ≤ κ)
    (earn : g ≤ 2*g-2*(rad+t)-4*(rad+t))
    (direct : total (metric I) (d₀.groups.flatMap Group.qs) + 4*α ≤ (B:Rat)*g)
    (cheap : total (metric I) d₀.transitions ≤ α)
    (left : anchors.length ≤ M) (right : d₀.groups.length ≤ M)
    (size : d₀.units + d₀.transitions.length ≤ M)
    (time : (scale M (4*Carve.cash B K):Rat)*t ≤ α)
    (mesh : η = Carve.Precision.unit I.vertices.length M (4*B) α)
    (task : job I A ∈ js) (le : limit ≤ (m:Rat)*η)
    (diam : ∀ z, I.d b.x z ≤ limit)
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (sub : es.Sublist (steps b.x b.y zs))
    (last : A b.y = true) (nn : 0 ≤ ρ) (close : Cuts.closeToEnds I p b.x b.y ρ)
    (here : job (Cuts.muted I p) A ∈ coreTasks) (cap : top limit js ≤ top limit coreTasks)
    (merged : Cuts.Covered I A t es) (protect : Cuts.Covered I A t H)
    (cost : Rat) (pay : 9*α ≤ cost ∨ (d₀.groups = [] ∧ d₀.transitions = [] ∧
      t = 0 ∧ shareOf I.vertices.length α ≤ cost)) :
    Cuts.Around I b.x b.y ρ zs H (Cuts.catalog (Cuts.muted I p) A coreTasks limit η m) ∨
      Offer I b (whole I A b (Carve.stock g (base d₀) B K) η limit m n
        (Carve.Precision.rounds I.vertices.length m) js d₀) zs
        (grid js limit η m) (top limit js)
        (total L b.gaps + total R b.gaps + cost - d₀.gain I/2) (24*ρ + 27*α) := by
  let cfg := Carve.stock g (base d₀) B K
  have rates : Rates I.vertices.length M cfg.small α η := mesh.symm ▸
    Carve.Precision.rates I.vertices.length M (4*B) ap
  have pr := rates.accurate (I := I) rfl right le
  have pp : 0 < Carve.Precision.rounds I.vertices.length m := Nat.succ_pos _
  have pt := pl.data tp rp (by grind) pp task rates.nn le diam
  have fund := funded pl.fits (Rat.le_of_lt ap) direct cheap pr
  have region := cover pl.samples gp tp rp ratio edge earn fund b.x
  have bd := Rat.le_trans fund.full (Carve.cash_le gp B K)
  have h := allowance (cfg := cfg) rates tp width left right size time pr cheap b L R ρ
  by_cases cut : Cuts.Around I b.x b.y ρ zs H (Cuts.catalog (Cuts.muted I p) A coreTasks limit η m)
  · exact .inl cut
  right
  apply Regions.offer (β := β) (t := t) (κ := κ) (α := α) (walks := walks) (es := es)
    (labels := Regions.areas I d₀ (rad+t+κ)) (δ := (Carve.cash B K:Rat)*g)
    (anchors := anchors) (points := pad b.x d₀ anchors cfg.large) (L := L) (R := R)
  · intro l r pair
    exact (full_interval (cfg := cfg) (pt l r pair) positive bd region
      (fun _ => pl.samples.common) (fun _ => pl.free) (marked pl.comp)
      part pl.margin incl sub last nn close here cap merged protect h.2).resolve_left cut
  have fee : fees I b cfg anchors (pad b.x d₀ anchors cfg.large) d₀ L R η limit t
      (Carve.Precision.rounds I.vertices.length m) ≤ total L b.gaps + total R b.gaps + cost := by
    rcases pay with large|⟨ng,nl,zero,small⟩
    · exact Rat.le_trans h.1 (by grind)
    exact Rat.le_trans (thin_fee ap rates.nn mesh le ng nl zero _ _ _ _ _ _) (by grind)
  change regular I b cfg anchors (pad b.x d₀ anchors cfg.large) d₀ L R η limit t _ ≤ _
  unfold regular
  grind

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
