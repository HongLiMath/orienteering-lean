import Orienteering.CarveInterior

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
theorem transfer (pins : ∀ z ∈ f.S, A z) (p : Together f.I (mark f.S) f.t u v) :
    Together f.J A f.t u v := by
  have mem : ∀ v, mark f.S v → v ∈ f.S := fun _ m => of_decide_eq_true m
  have yes : ∀ v, mark f.S v → f.covered v := fun _ m => f.covers net (net.thin (mem _ m))
  induction p with
  | refl v => exact .refl _
  | @ball u v hu d =>
    have r : f.covered v := keep_iff.mpr ⟨u,mem _ hu,d⟩
    exact .ball (pins _ (mem _ hu)) (by rw [f.same (yes _ hu) r]; exact d)
  | @link u v hu hv d =>
    exact .link (pins _ (mem _ hu)) (pins _ (mem _ hv))
      (by rw [f.same (yes _ hu) (yes _ hv)]; exact d)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

include net start in
theorem near_sample (m : f.base v) : Nearby f.J f.t f.S v := by
  have mv := f.image_near net start m
  obtain ⟨z,mz,dz⟩ := keep_iff.mp mv
  have eq : f.J.d z v = f.J.d z (f.image v) := by rw [f.cost,f.cost,f.here mv]
  exact ⟨z,mz,by rw [eq,f.same (f.covers net (net.thin mz)) mv]; exact dz⟩

include net start in
theorem merged (pins : ∀ v ∈ f.S, A v) (pos : 0 ≤ lam)
    (l : f.base u) (r : f.base v) :
    (sample f.J A lam f.t).rep u = (sample f.J A lam f.t).rep v := by
  have chains : Chains f.J f.t f.S := fun _ inc _ mu _ mv => f.transfer net inc
    (net.chain _ (fun _ m => decide_eq_true m) _ mu _ mv)
  exact (chains.near pins (f.near_sample net start l) (f.near_sample net start r)).merged
    pos net.clock

include net start in
theorem zones {M : Nat} {ls : List (V × V)} {groups : List (Group V)}
    {walks : Group V → List (V × V)}
    (d : Service f.J g α κ n M x y qs es Z A groups ls walks)
    (sub : chain x es ⊆ xs) (sep : 4*g < f.gap) :
    ∀ j ∈ groups, ∀ v, j.zone.allowed v → f.base v := by
  intro j mj v mv
  obtain ⟨z,mz,le⟩ := d.near _ mj _ mv
  exact f.within net start (f.safe (f.covers net (sub mz))) (by grind)

include net start in
theorem marked {M : Nat} {ls : List (V × V)} {groups : List (Group V)}
    {walks : Group V → List (V × V)}
    (d : Service f.J g α κ n M x y qs es Z A groups ls walks)
    (sub : chain x es ⊆ xs) (sep : 4*g < f.gap) :
    Reserve.Marked groups walks f.base := by
  intro j mj e me
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ((d.applies j mj).2 e me)
  have safe := f.zones net start d sub sep j mj
  exact ⟨safe _ l,safe _ r⟩

end Region

end Orienteering.Discount.Carve
