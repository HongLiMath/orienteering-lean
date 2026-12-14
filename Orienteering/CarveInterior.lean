import Orienteering.CarveRegion

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


namespace Region
variable (f : Region V) (net : Nets f.I f.t b xs f.S P) (start : f.start ∈ xs)

include net in
omit [DecidableEq V] in
theorem covers {v : V} (mv : v ∈ xs) : f.covered v :=
  keep_iff.mpr (net.covers v mv)

include net in
theorem agrees : Agrees f.I f.J xs :=
  fun _ u _ v => f.same (f.covers net u) (f.covers net v)

include net start in
theorem image_near {v : V} (m : f.base v) : f.covered (f.image v) := by
  unfold image retract
  split
  · next yes =>
    rcases (Bool.or_eq_true _ _).mp yes with l|r
    · exact l
    have eq : v = f.origin := of_decide_eq_true r
    subst v
    simpa [base] using m
  exact f.covers net start

include net start in
theorem distant {v : V} (m : f.base v) (u : V) (no : ¬f.base u) :
    f.gap ≤ f.J.d v u := by
  have mv := f.image_near net start m
  have off : ¬f.covered f.origin := fun h => no (by simp [base,h])
  have eq : u = f.origin := by
    apply Classical.byContradiction
    exact fun h => no (by simp [base,h])
  subst u
  have ne : f.image v ≠ f.origin := fun eq => off (eq ▸ mv)
  rw [f.J.symm,f.cost,f.origin_fixed]
  have d := f.post.away f.I (show f.image v ≠ f.post.root from ne)
  rwa [show f.post.amount = f.gap by simp [post,off]] at d

include net start in
theorem within {u v : V} (hu : f.base u) (lt : f.J.d u v < f.gap) : f.base v :=
  Classical.byContradiction fun hv => Rat.not_le.mpr lt (f.distant net start hu v hv)

include net start in
theorem near_root {u : V} (m : f.base u) :
    ∃ z ∈ P, f.J.d z u ≤ b+f.t := by
  have mu := f.image_near net start m
  obtain ⟨v,mv,dv⟩ := keep_iff.mp mu
  obtain ⟨z,mz,dz⟩ := net.roots _ (net.thin mv)
  have tri := f.I.triangle z v (f.image u)
  have keepZ := f.covers net (net.coarse mz)
  refine ⟨z,mz,?_⟩
  have eq : f.J.d z u = f.J.d z (f.image u) := by
    rw [f.cost,f.cost,f.here mu]
  rw [eq,f.same keepZ mu]
  grind

include net start in
theorem sites (inc : P ⊆ Z) (fix : ∀ v ∈ Z, A v)
    (sep : g+2*f.t < f.gap) :
    Sites f.J (marks A Z) f.base g f.t (b+f.t) (b+f.t) P := by
  constructor
  · intro u v m d
    exact f.near_root net start (f.within net start m (by grind))
  intro u m
  obtain ⟨z,mz,d⟩ := f.near_root net start m
  exact ⟨z,(Bool.and_eq_true _ _).mpr ⟨fix z (inc mz),decide_eq_true (inc mz)⟩,d⟩

include net start in
theorem neighborhood (sep : b+f.t+κ < f.gap) :
    Neighborhood f.J f.base (b+f.t) κ (fun v => f.base v) := by
  intro u v m d
  exact f.within net start m (by grind)

end Region

end Orienteering.Discount.Carve
