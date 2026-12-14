import Orienteering.BandCommonLeaf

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
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}

theorem edit_inserted (J : Instance V) (A : V → Bool)
    (m : (F,G) ∈ edits ds z es u vs) :
    ∃ i, ∃ v ∈ vs, Insert J A F G i v := by
  induction vs generalizing es u with
  | nil => contradiction
  | cons a vs ih =>
    rcases List.mem_cons.mp m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨u,a,.head _,splice J A es ds u a z⟩
    obtain ⟨i,v,mv,ins⟩ := ih h
    exact ⟨i,v,.tail _ mv,ins⟩

theorem inserted (J : Instance V) (pin : A u)
    (m : (F,G) ∈ loop H u front) :
    ∃ i, ∃ v ∈ front, Insert J A F G i v := by
  cases front with
  | nil => contradiction
  | cons a vs =>
    rcases List.mem_cons.mp m with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨u,a,.head _,extend_insert J (.inl pin) a⟩
    obtain ⟨i,v,mv,ins⟩ := edit_inserted J A h
    exact ⟨i,v,.tail _ mv,ins⟩

theorem local_fee (J : Instance V) (pin : A u) (fixed : A x)
    (pos : 0 ≤ l) (m : (F,G) ∈ loop H u front)
    (links : Pivot.Links J A H vs φ c) :
    let fs := (Growth.run J A l).periods
    let X := Growth.Completion.keep J H fs
    ∃ v ∈ front, ∀ y, ∀ d ∈ views J x y A l F G,
      ∀ z, A z → insertion J fs H F vs c z d.2 ≤
        2*c + Rebate.prefixPeak J X l u front + 4*prices fs (across z v) := by
  intro fs X
  obtain ⟨i,v,mv,step⟩ := inserted J pin m
  have hist := (record J A pos).1
  have pr := pruned hist H
  have cost := Rebate.earned hist pr links pos (Rebate.before m)
  have pk := Rebate.peak_bound J l X (pr.fixed pin) (fun _ h => pr.used h) m
  refine ⟨v,mv,?_⟩
  intro y d md z fixedZ
  have paid := (all_views step fixed y pos md).2.2.2 z fixedZ
  have bound {a b c d e f : Rat} (h : a ≤ b) (g : b ≤ c) (k : d ≤ 2*e) :
      2*f+a+2*d ≤ 2*f+c+4*e := by grind
  exact bound cost pk paid

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
