import Orienteering.BandPrefixSet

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/-- With no gaps the ordinary Euler walk is selected independently of
all rewards. Its set of visits contains the entire view. -/
theorem chosen_visits (J : Instance V) (par : Euler.Parity x y H) (fixed : A x)
    (pins : ∀ ⦃w⦄, A w = true → w ∈ xs) {T : Prune.Graph V}
    (span : Gap.Spans T xs (H ++ es)) :
    let b := plan J (J.d x) x y [] 0 [] H
    xs ⊆ route x y (b.choose J xs es) := by
  intro b
  have h := build J par fixed
  have geo := fun (ds : Pairs V) (ok : ∀ e ∈ ds, b.allowed e) =>
    Boundary.geometry Rat.le_refl h.lip h.root h.survive h.ordered h.outside ok
  have pin : ∀ g ∈ b.gaps, g.l ∈ xs ∧ g.r ∈ xs := by simp [b,plan]
  have cov := (Gap.gaps (I:=J) span (pins fixed) pin h.pattern
    (fun e _ => common_expand J (J.d x) x Rat.le_refl [] e) geo).1
  have zero : b.gaps.length = 0 := rfl
  rw [Growth.Completion.Plan.choose]
  simp only [zero, Nat.lt_irrefl, false_and,if_false]
  exact cov

theorem through_tidy (x y : V) (w : List V) (mem : z ∈ route x y w) :
    z ∈ route x y (tidy x y w) := by
  simp only [route,List.mem_cons,List.mem_append,mem_tidy] at mem ⊢
  grind

theorem through_map (x y : V) (w : List V) (keep : M z) (mem : z ∈ route x y w) :
    z ∈ route x y (tidy x y (w.map (retract x M))) := by
  apply through_tidy
  simp only [route,List.mem_cons,List.mem_append] at mem ⊢
  rcases mem with a|b|c
  · exact .inl a
  · exact .inr (.inl (List.mem_map.mpr ⟨z,b,by simp [retract,keep]⟩))
  exact .inr (.inr c)

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
