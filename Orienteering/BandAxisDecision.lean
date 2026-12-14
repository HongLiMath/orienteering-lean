import Orienteering.BandAxisOutsideSplit

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


structure Scales (c : Parameters) (g β ρ γ R : Rat) : Prop where
  nn : 0 ≤ β
  gp : 0 < g
  k : 3 ≤ c.K
  kc : c.K ≤ c.C
  bd : (c.C:Rat)*g ≤ β
  scale : β ≤ (c.F:Rat)*((c.C:Rat)*g)
  rn : 8*γ ≤ ρ
  pos : 0 ≤ γ
  small : γ ≤ R

theorem Scales.ap (h : Scales c g β ρ γ R) : 0 ≤ (c.C:Rat)*g :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt h.gp)

theorem Segment.decide (s : Segment c I a g β R k k' x y es ps ds n)
    (scale : Scales c g β ρ γ R)
    (lim : Exterior I a γ (chain x es) ds) :
    let book := build c I a b g β ρ scale.nn
    let α := (c.C:Rat)*g
    let vs := chain x es
    PlacedAt I a b book β ρ (markers x y ps) i j lo hi x y vs →
    Orienteering.Grid.fee I a R y (book.node I a b j) = 0 →
    Divides I a b book β ρ (markers x y ps) i j lo hi x y vs ds ∨
      Portion I a b book R (24*ρ+27*α) i j vs (guaranteed I x y β α ps vs.length) vs.length := by
  intro book α vs ad free
  rcases s.seq.word with ⟨rfl,rfl,rfl⟩|⟨o,rfl⟩
  · exact .inr (single_column c I a b x g ρ _ scale.nn scale.ap ad.assigned free)
  obtain ⟨w,guess,rfl,pins,sample⟩ := s.choose
  have h := s.seq.windows s.once
  have ord := s.seq.ordered s.once s.hit s.order
  have hit := s.hit
  have sm := s.small
  have bound := s.lim
  have once := s.once
  unfold vs at ad ⊢
  rw [chain_steps] at h lim hit sm bound once sample ad ⊢
  have sz : n ≤ c.M := by have := s.cap; omega
  rcases split_or_portion c I a b scale.nn scale.gp scale.k scale.kc scale.bd
      scale.scale scale.rn scale.pos scale.small lim ⟨once,bound,sm⟩ guess h sz
      s.seq.path.2.2 sample hit ord s.seq.path.2.1 pins s.cost ad free with cut|part
  · exact .inl cut
  have cnt : 1 ≤ (route x y o).length := Nat.succ_pos _
  exact .inr ⟨part.1,part.2.weaken (per_piece scale.ap cnt I x y β _) cnt⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
