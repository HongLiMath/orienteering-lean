import Orienteering.CarveTransfer

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


def keep (I : Instance V) (S : List V) (t : Rat) (x : V) :=
  S.any fun v => decide (I.d v x ≤ t)

omit [DecidableEq V] in
theorem keep_iff : keep I S t x ↔ Nearby I t S x := by
  simp [keep,Nearby]

omit [DecidableEq V] in
theorem agrees_focus (x : V) (h : ∀ z ∈ xs, mask z) : Agrees I (focused I x mask) xs := by
  intro a ma b mb
  simp [focused,retract,h _ ma,h _ mb]

omit [DecidableEq V] in
theorem stored (nn : 0 ≤ t) (h : ∀ y, Nearby I t S y → mask y) (m : x ∈ S) :
    mask x := h x ⟨x,m,by rw [I.diag]; exact nn⟩

/-- A chain may use intermediate vertices outside the sample list.
A ball step from a permanent sample still lies in the retained set. -/
theorem focus_together (x : V) (nn : 0 ≤ t) (h : ∀ y, Nearby I t S y → mask y)
    (pins : ∀ z ∈ S, A z) (p : Together I (mark S) t u v) :
    Together (focused I x mask) A t u v := by
  have mem : ∀ y, mark S y → y ∈ S := fun _ hy => of_decide_eq_true hy
  induction p with
  | refl u => exact .refl _
  | @ball u v hu d =>
    have l := stored nn h (mem _ hu)
    have r := h v ⟨_,mem _ hu,d⟩
    exact .ball (pins _ (mem _ hu)) (by simpa [focused,retract,l,r] using d)
  | @link u v hu hv d =>
    have l := stored nn h (mem _ hu)
    have r := stored nn h (mem _ hv)
    exact .link (pins _ (mem _ hu)) (pins _ (mem _ hv)) (by simpa [focused,retract,l,r] using d)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

theorem focus_chains (x : V) (nn : 0 ≤ t) (h : ∀ y, Nearby I t S y → mask y)
    (c : Chains I t S) : Chains (focused I x mask) t S := by
  intro A pins u mu v mv
  exact focus_together x nn h pins (c _ (fun _ m => decide_eq_true m) u mu v mv)

omit [DecidableEq V] in
theorem focus_near (nn : 0 ≤ t) (h : ∀ y, Nearby I t S y → mask y)
    (m : Nearby I t S (retract x mask v)) : Nearby (focused I x mask) t S v := by
  obtain ⟨y,my,hy⟩ := m
  refine ⟨y,my,?_⟩
  change I.d (retract x mask y) (retract x mask v) ≤ _
  rw [show retract x mask y = y by simp [retract,stored nn h my]]
  exact hy

theorem focus_merged (nn : 0 ≤ t) (h : ∀ y, Nearby I t S y → mask y)
    (c : Chains I t S) (pins : ∀ z ∈ S, A z) (pos : 0 ≤ lam)
    (l : Nearby I t S (retract x mask u)) (r : Nearby I t S (retract x mask v)) :
    (sample (focused I x mask) A lam t).rep u = (sample (focused I x mask) A lam t).rep v :=
  ((focus_chains x nn h c).near pins (focus_near nn h l) (focus_near nn h r)).merged pos nn

end Orienteering.Discount.Carve
