import Orienteering.BandAxisTrace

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

def Separate (p : V → Rat) (x y : V) (β : Rat) (w : Guess V) :=
  ∀ z ∈ centres w.steps, ∀ e ∈ gaps w.steps,
    (e.1 ≠ x ∧ p z ≤ p e.1 + β) ∨ (e.2 ≠ y ∧ p e.2 ≤ p z + β)

theorem within_side (sep : Separate s.p s.x s.y s.β w)
    (lip : ∀ u v, s.p v - s.p u ≤ J.d u v)
    (mz : z ∈ centres w.steps) {h : Gap.Slot V} (mh : h ∈ (plan s J w).gaps) :
    (∀ v, J.d z v ≤ 4*s.β → h.low v) ∨ (∀ v, J.d z v ≤ 4*s.β → h.high v) := by
  change h ∈ (board s J w).gaps at mh
  rw [slots] at mh
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp mh
  rcases sep z mz e m with ⟨ne,l⟩|⟨ne,r⟩
  · left
    intro v d
    simp only [slot,if_neg ne,Carve.Band.Boundary.left,decide_eq_true_eq]
    have := lip z v
    grind
  right
  intro v d
  simp only [slot,if_neg ne,Carve.Band.Boundary.left,decide_eq_true_eq]
  have hv := lip v z
  rw [J.symm] at hv
  grind

theorem groups_side (sep : Separate s.p s.x s.y s.β w)
    (lip : ∀ u v, s.p v - s.p u ≤ J.d u v) (bd : 4*s.g + κ + limit ≤ 4*s.β)
    (loc : ∀ j ∈ (board s J w).groups, Local J w.fixed w.anchors κ α j) :
    ∀ j ∈ (board s J w).groups, ∀ h ∈ (plan s J w).gaps,
    (∀ v, around J limit j v → h.low v) ∨ (∀ v, around J limit j v → h.high v) := by
  intro j m h mh
  have hub := (loc j m).hub s.x
  obtain ⟨z,mz,d⟩ := near_centre m hub.allowed
  have le (v : V) (hv : around J limit j v) : J.d z v ≤ 4*s.β := by
    obtain ⟨u,mu,hu⟩ := hv
    have d₁ := hub.diam _ _ hub.allowed mu
    have d₂ := J.triangle z (hubAt s.x j) u
    have d₃ := J.triangle z u v
    have := J.nonneg (hubAt s.x j) u
    grind
  rcases within_side sep lip mz mh with l|r
  · exact .inl (fun v p => l v (le v p))
  exact .inr (fun v p => r v (le v p))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
