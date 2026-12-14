import Orienteering.CarveClip

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


variable {J : Instance V}

theorem change_chains (net : Nets I t b xs S P)
    (eq : ∀ u v, Nearby I t S u → Nearby I t S v → J.d u v = I.d u v) :
    Chains J t S := by
  intro A fix x mx y my
  have mem : ∀ z, mark S z → z ∈ S := fun _ h => of_decide_eq_true h
  have near : ∀ z, mark S z → Nearby I t S z := fun _ m => net.covers _ (net.thin (mem _ m))
  have p := net.chain (mark S) (fun _ m => decide_eq_true m) _ mx _ my
  clear mx my
  induction p with
  | refl => exact .refl _
  | @ball u v hu d =>
    have r : Nearby I t S v := ⟨u,mem _ hu,d⟩
    exact .ball (fix _ (mem _ hu)) (by rw [eq _ _ (near _ hu) r]; exact d)
  | @link u v hu hv d =>
    exact .link (fix _ (mem _ hu)) (fix _ (mem _ hv))
      (by rw [eq _ _ (near _ hu) (near _ hv)]; exact d)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem Nets.change (net : Nets I t b xs S P)
    (eq : ∀ u v, Nearby I t S u → Nearby I t S v → J.d u v = I.d u v) :
    Nets J t b xs S P := by
  refine ⟨net.clock,net.thin,net.coarse,change_chains net eq,?_,?_⟩
  · intro z m
    obtain ⟨u,mu,du⟩ := net.covers z m
    exact ⟨_,mu,by rw [eq _ _ (net.covers _ (net.thin mu)) (net.covers _ m)]; exact du⟩
  intro z m
  obtain ⟨u,mu,du⟩ := net.roots z m
  exact ⟨_,mu,by rw [eq _ _ (net.covers _ (net.coarse mu)) (net.covers _ m)]; exact du⟩

theorem Chart.nets (c : Chart V) (net : Nets c.I t b xs S P)
    (room : ∀ z ∈ xs, c.I.d c.x z + t ≤ c.B) :
    Nets c.metric t b xs S P := by
  have fits : ∀ z, Nearby c.I t S z → c.I.d c.x z ≤ c.B := by
    intro z h
    obtain ⟨v,mv,d⟩ := h
    have := room v (net.thin mv)
    have := c.I.triangle c.x v z
    grind
  exact net.change fun _ _ hu hv => c.same (fits _ hu) (fits _ hv)

omit [DecidableEq V] in
theorem first_bound (sp : Sparse I g K (x::xs)) (nn : 0 ≤ g)
    (y : V) (m : y ∈ x::xs) : I.d x y ≤ (K:Rat)*g := by
  rcases List.mem_cons.mp m with eq|my
  · subst y; rw [I.diag]; exact Rat.mul_nonneg Rat.natCast_nonneg nn
  have one : 1 ≤ K := by
    by_cases z : K = 0
    · have h := sp [] (List.nil_sublist _) (Nat.zero_le _)
      subst K
      change 0 < 0*g at h
      rw [Rat.zero_mul] at h
      exact False.elim (Rat.not_le.mpr h Rat.le_refl)
    omega
  have h := sp [x,y] ((List.singleton_sublist.mpr my).cons₂ x) (Nat.succ_le_succ one)
  rw [Strip.along,Strip.along,Rat.add_zero] at h
  exact Rat.le_of_lt h

end Orienteering.Discount.Carve
