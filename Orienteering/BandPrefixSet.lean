import Orienteering.VirtualRetained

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

variable {pairs : List (Pairs V × Pairs V)}

/-- Take the first insertion whose promotion contains the entire
requested set. Earlier promotions can lose vertices again. -/
theorem first_promotion (seq : Sequence J A H pairs)
    (hist : History J A l fs s) (fixed : A x) (span : ∀ w, s.rep w = s.rep x)
    (low : ¬ zs ⊆ Growth.Completion.keep J H fs)
    (m : (F,G) ∈ pairs) (high : zs ⊆ Growth.Completion.keep J G fs) :
    ∃ p ∈ pairs, (∃ i j, Insert J A p.1 p.2 i j) ∧
      (∀ w, A w = true ∨ onPath H w → A w = true ∨ onPath p.1 w) ∧
      zs ⊆ promoted J p.1 p.2 fs ∧ ¬ zs ⊆ Growth.Completion.keep J p.1 fs := by
  induction seq with
  | stop => contradiction
  | @next H H' i j ps step tail ih =>
    by_cases now : zs ⊆ promoted J H H' fs
    · exact ⟨_,.head _,⟨i,j,step⟩,fun _ w => w,now,low⟩
    have short : ¬ zs ⊆ Growth.Completion.keep J H' fs :=
      fun sub => now (fun {_} m => step.upper_subset hist fixed span (sub m))
    rcases List.mem_cons.mp m with same|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      contradiction
    obtain ⟨p,mp,move,sub,all,no⟩ := ih short rest
    exact ⟨p,.tail _ mp,move,fun w h => sub w ((step.pins w).mpr (.inl h)),all,no⟩

theorem joint_view (J : Instance V) (fixed : A x) (pin : A u) (y : V) (pos : 0 ≤ l)
    (H : Pairs V) (front : List V) (zs : List V)
    (cover : ∀ w ∈ zs, (A w = true ∨ onPath H w) ∨ w ∈ front)
    (gap : ¬ zs ⊆ Growth.Completion.keep J H (Growth.run J A l).periods) :
    let fs := (Growth.run J A l).periods
    ∃ p ∈ loop H u front, ∃ d ∈ views J x y A l p.1 p.2,
      d.2 ∈ zs ∧ d.2 ∈ front ∧ zs ⊆ d.1 ∧
      d.1 ⊆ promoted J p.1 p.2 fs ∧ d.2 ∉ Growth.Completion.keep J p.1 fs := by
  intro fs
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  obtain ⟨K,last,sub⟩ := loop_cover J pin H front
  have reach : zs ⊆ Growth.Completion.keep J K fs := by
    intro w m
    exact (sub w (cover w m)).elim (pruned hist K).fixed (pruned hist K).used
  rcases last with rfl|⟨U,m⟩
  · contradiction
  obtain ⟨p,mp,⟨i,j,mv⟩,pins,all,no⟩ :=
    first_promotion (loop_seq J pin H front) hist fixed span gap m reach
  obtain ⟨d,md,mem,cov,small,out⟩ := targeted mv fixed y pos all no
  refine ⟨p,mp,d,md,mem,?_,cov,small,out⟩
  rcases cover d.2 mem with old|new
  · exact False.elim (out ((pins _ old).elim (pruned hist p.1).fixed (pruned hist p.1).used))
  exact new

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
