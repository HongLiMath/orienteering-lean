import Orienteering.BandSourcePrice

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

noncomputable def sources (J : Instance V) (H : List (V × V)) (fs : List (Frame V)) (ds : List (V × V)) :=
  prices fs (met (members (roots J H (ds.map Prod.fst))))

theorem forest (hist : History J A r fs s) (lg : Ledger J A r fs s rows)
    (fixed : A x) (span : ∀ w, s.rep w = s.rep x) (paths : Anchored J A es anchors)
    (incl : ∀ z, A z = true → z ∈ route x y xs)
    (adj : Adjacent J l r (cap J x) η) :
    let us := Growth.Completion.keep J es fs
    Growth.cost J (real J es fs us) + 2*time fs + 2*prices fs (unit es anchors) ≤
      2*prices fs (met (vertices x y xs)) +
      2*l*(value J us - reward J x y xs) + 2*((J.vertices.length:Rat)*η) := by
  intro us
  have pr := Growth.Completion.pruned hist es
  have deg := forest_cost pr fixed span paths
  rw [lg.met_eq] at deg
  have alloc := lg.earlier hist adj (hist.deadline fixed (cap_bound J x)) (X:=vertices x y xs) incl
  have pay := ordinary_payment (F:=members us) alloc (by
    intro w
    by_cases m : members us w
    · exact .inl m
    exact .inr (.inl (pr.all.cover trivial m)))
  rw [lg.met_eq,Strip.same_value,Strip.actual]
  unfold members at pay deg
  dsimp only [us] at pay ⊢
  rw [Rat.mul_assoc 2 l]
  grind

theorem exact_surcharge (hist : History J A lam fs s) (lg : Ledger J A lam fs s rows)
    (x y : V) (xs : List V) :
    2*length J x y xs + surcharge J rows fs x y xs =
      4*prices fs (met (vertices x y xs)) := by
  have eq := (lg.comparison hist x y xs (List.nil_sublist _)).spec.1
  rw [lg.met_eq]
  unfold Growth.Param.surcharge
  grind

private theorem quota_bill {d u f h e b r w c a k z s q : Rat}
    (pay : d-r ≤ h+e)
    (red : h+2*u+r ≤ b+2*f+2*k) (short : w ≤ c)
    (base : 2*b+s = 4*u)
    (le : c+a ≤ 2*b+4*z*q+s+(d+a)-4*k) :
    w+d ≤ 2*b+4*z*q+4*f+2*e := by
  grind

theorem quota (sel : Selection I a R (route x y xs) qs)
    (all : ∀ z ∈ route x y xs, M z)
    (pair : Paired (requests x y qs) ts)
    (rep : Covers (focused I x M) (mark x y x y (requests x y qs)) (arcs ts) vs) (pos : 0 ≤ lam) (err : Rat) :
    let J := focused I x M
    let ds := requests x y qs
    let A := mark x y x y ds
    let Z := zoneOf M A
    let g := Growth.run J A lam
    let H := arcs ts
    let bs := Zone.pool J Z g.periods ds
    Z.Legal H → total (metric J) H - rebate bs ts ≤ reference J Z g.periods ds x y xs + err →
    ∀ rule ∈ rules H g.periods, ∀ r, value J (Growth.Completion.keep J H g.periods) < r →
      r ≤ value J (larger J H g.periods rule) →
      ∃ w ∈ packet I x y M A H lam, r ≤ reward I x y w ∧
        length I x y w + total (metric I) H ≤
          2*length I x y xs + 4*lam*(r - reward I x y xs) + 4*prices g.periods (met (members vs)) + 2*err := by
  intro J ds A Z g H bs ok pay
  have stop := all _ (Strip.endpoints (Strip.route_ends x y xs)).2
  have paths := rep.paths pair
  have fit := setup J pair
  have ct : Contacts J x R 0 [] (route x y xs) := by simp [Contacts]
  have fee : total (metric J) H = total (metric I) H := paid_edges ok I x
  have hist := (record J A pos).1
  have red := source_price hist rep xs
  obtain ⟨_,rows,l,cover⟩ := interpolate_original fit ct Rat.le_refl pos paths (includes sel)
  have eq := exact_surcharge hist l x y xs
  intro rule m r lo hi
  obtain ⟨w,mem,re,le⟩ := cover rule m r lo hi
  obtain ⟨short,more⟩ := back_to I x stop w
  refine ⟨_,List.mem_map.mpr ⟨w,.tail _ mem,rfl⟩,Rat.le_trans re more,?_⟩
  rw [empty_eq,change] at le
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all]
  rw [← fee]
  exact quota_bill pay red short eq le

end Whole

end Orienteering.Discount.Carve.Band.Boundary
