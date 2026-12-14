import Orienteering.CarveFocus

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


variable {base : V → Bool}

/-- The fine samples make the entire retained part of a window merge.
Only the coarser list is charged as anchors in the ring argument. -/
structure Nets (I : Instance V) (t b : Rat) (xs S P : List V) : Prop where
  clock : 0 ≤ t
  thin : S ⊆ xs
  coarse : P ⊆ xs
  chain : Chains I t S
  covers : ∀ z ∈ xs, Nearby I t S z
  roots : ∀ z ∈ xs, Nearby I b P z

def patch (I : Instance V) (x : V) (mask : V → Bool) (S : List V) (t : Rat) :=
  fun v => Nearby I t S (retract x mask v)

variable (net : Nets I t b xs S P) (h : ∀ y, Nearby I t S y → mask y)

include net h in
omit [DecidableEq V] in
theorem Nets.agrees (x : V) : Agrees I (focused I x mask) xs :=
  agrees_focus x (fun v m => h v (net.covers v m))

include net h in
omit [DecidableEq V] in
theorem Nets.near_root (m : patch I x mask S t v) :
    ∃ z ∈ P, (focused I x mask).d z v ≤ b+t := by
  obtain ⟨u,mu,du⟩ := m
  obtain ⟨z,mz,dz⟩ := net.roots u (net.thin mu)
  have inZ := h _ (net.covers _ (net.coarse mz))
  have le := I.triangle z u (retract x mask v)
  refine ⟨_,mz,?_⟩
  change I.d (retract x mask z) (retract x mask v) ≤ _
  rw [show retract x mask z = z by simp [retract,inZ]]
  grind

include net h in
theorem Nets.sites (inc : P ⊆ Z) (fix : ∀ z ∈ Z, A z)
    (nn : 0 ≤ g+2*t) (rim : ∀ u v, base u →
      (focused I x mask).d u v ≤ g + 2*t → patch I x mask S t v) :
    Sites (focused I x mask) (marks A Z) base g t (b+t) (b+t) P := by
  refine ⟨fun u v hu d => net.near_root h (rim u v hu d),?_⟩
  intro u hu
  obtain ⟨v,mv,dv⟩ := net.near_root h (rim u u hu (by rw [Instance.diag]; exact nn))
  exact ⟨v,(Bool.and_eq_true _ _).mpr ⟨fix v (inc mv),decide_eq_true (inc mv)⟩,dv⟩

include net h in
theorem Nets.early (pins : ∀ v ∈ S, A v) (pn : 0 ≤ lam)
    (left : patch I x mask S t u) (right : patch I x mask S t v) :
    (sample (focused I x mask) A lam t).rep u =
    (sample (focused I x mask) A lam t).rep v :=
  focus_merged net.clock h net.chain pins pn left right

include net in
omit [DecidableEq V] in
theorem Nets.whole (hx : x ∈ xs) (v : V) :
    patch I x (keep I S t) S t v := by
  unfold patch retract
  split
  · exact keep_iff.mp ‹_›
  exact net.covers x hx

end Orienteering.Discount.Carve
