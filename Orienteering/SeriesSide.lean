import Orienteering.SeriesScheme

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


/-- The same state of an interior record is used for both neighboring
pairs. Its definition only refers to prices at its own multiplier. -/
structure Side (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lam limit : Rat)
    (n p₀ : Nat) (anchors : List V) (d : Layout V) (η : Rat) (walks : Group V → Pairs V)
    (Z : Region V) (κ ceiling δ goal cash : Rat) (ts : List (Trip V)) : Prop where
  mem : ts ∈ pool I A cfg lam
  size : ts.length ≤ cfg.small
  loops : ∀ z ∈ ts, Loop I A anchors Z κ z
  saved : goal ≤ saving I (run I A lam).periods anchors (endpoint I A lam limit n p₀ d ts)
  caseOf : (ts = [] ∧ referenceCost I A lam η limit d p₀ walks ≤ cash) ∨
    ∃ rs ∈ catalogAt I A lam cfg.g cfg.base cfg.large,
      Supply I A (run I A lam).periods anchors Z d.start κ ceiling δ rs

variable {cash goal : Rat}

theorem sized (nn : 0 ≤ κ) (size : ts.length ≤ cfg.small)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ) :
    directCost I d₀ η limit 0 p₀ + (ts.length : Rat)*κ ≤ δ :=
  by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) nn
    have := u.enough
    grind

theorem Side.small (v : Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ goal cash ts)
    (nn : 0 ≤ κ) (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ)
    (area : Admissible b s Z) :
    Small I A b s anchors κ d₀ η limit p₀ δ ts :=
  ⟨⟨_,area,v.loops⟩,sized nn v.size u⟩

include c in
theorem select_side (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (merged : ∀ j ∈ d₀.groups, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (cases : referenceCost I A lam η limit d₀ p₀ walks ≤ cash ∨
      Heavy I A cfg lam anchors d₀ walks points)
    (floor : goal ≤ d₀.width I b.a - movement I d₀ cash) (high : goal ≤ ceiling) :
    ∃ ts, Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ goal cash ts := by
  rcases cases with low | big
  · refine ⟨[],.head _,Nat.zero_le _,by simp,?_,.inl ⟨rfl,low⟩⟩
    simpa only [endpoint,arcs,List.flatMap_nil,List.append_nil] using
      Rat.le_trans floor (c.single_saving pos low)
  obtain ⟨⟨ts,m,sz,stock⟩,full⟩ := stocks c pos u marked merged big
  rw [c.ready.first] at full
  have h := Rat.le_trans high (stock.bound (record I A pos).1 (c.single_direct pos pn))
  unfold select at h
  split at h
  · refine ⟨[],.head _,Nat.zero_le _,by simp,?_,.inr full⟩
    simpa only [endpoint,arcs,List.flatMap_nil,List.append_nil] using h
  exact ⟨ts,m,Nat.le_of_eq sz,stock.loops,h,.inr full⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
