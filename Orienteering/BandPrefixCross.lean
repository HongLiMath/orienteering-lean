import Orienteering.BandPriceTotal

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}

/-- Stop after any prefix whose promoted trees already cover the quota.
The crossing returned here precedes the end of that prefix, even when
the retained reward falls again later. -/
theorem prefix_cross (hist : History J A l fs s) (span : ∀ w, s.rep w = s.rep x)
    (fixed : A x) (pin : A u) (par : Euler.Parity x y H)
    (paths : Anchored J A H anchors)
    (rep : ∃ a ∈ anchors, A a ∧ (seed J H).name u = (seed J H).name a)
    (low : value J (Growth.Completion.keep J H fs) < goal)
    (hit : ∃ p ∈ loop H u front, goal ≤ value J (promoted J p.1 p.2 fs)) :
    ∃ p ∈ loop H u front, crosses J fs goal p ∧
      charge J fs anchors p.1 - charge J fs anchors H ≤ prior J u front ∧
      ∃ i j, Insert J A p.1 p.2 i j := by
  obtain ⟨⟨P,Q⟩,m,hi⟩ := hit
  obtain ⟨⟨U,W⟩,mp,cr⟩ := (loop_seq J pin H front).jump hist fixed span low m hi
  have det := prior_le (vs:=front) (F:=U) (G:=W) hist paths pin rep mp
  obtain ⟨_,_,move⟩ := loop_valid (F:=U) (G:=W) par paths pin rep mp
  exact ⟨_,mp,cr,det,move⟩

/-- Every prefix that covers a list of sufficiently valuable vertices
provides a stopping point. No query to the comparison walk is used. -/
theorem prefix_hit (hist : History J A l fs s) (span : ∀ w, s.rep w = s.rep x)
    (fixed : A x) (pin : A u)
    (low : value J (Growth.Completion.keep J H fs) < goal)
    (high : goal ≤ value J zs)
    (cover : ∀ w ∈ zs, (A w = true ∨ onPath H w) ∨ w ∈ front) :
    ∃ p ∈ loop H u front, goal ≤ value J (promoted J p.1 p.2 fs) := by
  obtain ⟨p,m,_,reach⟩ := loop_jump fixed pin hist span low high cover
  exact ⟨p,m,reach⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
