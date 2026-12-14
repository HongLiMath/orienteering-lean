import Orienteering.LandmarkScale

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


/-- No comparison walk appears in the generator. A row contains
the interior landmarks and one candidate for the specified paths. -/
def options (I : Instance V) (r : Settings V) (u v : V) (w : Rat) (n : Nat)
    (row : List V × Result V × Nat) :=
  let pins := route u v row.1
  (proposals I u w (setting I r u w pins) pins row.2.1 n).map (fun y => (row.1,y))

def menu (I : Instance V) (r : Settings V) (u v : V) (w : Rat) (n k : Nat) :=
  (solve I (localize I r u w) u v k).flatMap (options I r u v w n)

include ok in
theorem menu_entry (wp : 0 < w)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ w) (sites : Net I u w points)
    (room : 100*size ≤ (n:Rat)*w) (enough : Enough I r u v ys points w size n)
    (sub : ys.Sublist xs) (len : xs.length+1 ≤ r.count)
    (m : ys ∈ Refine.landmarks I k) :
    let pins := route u v ys
    let s := setting I r u w pins
    ∃ f, (ys,f) ∈ menu I r u v w n k ∧ Rich I s pins (steps u v xs) size f := by
  let l := localize I r u w
  have inside : ∀ z ∈ route u v xs, l.zone.allowed z := by
    intro z mz
    have := central _ mz
    exact decide_eq_true (show I.d u z ≤ 250*w by grind)
  have guess : ys ∈ guesses I l u v k := by
    apply List.mem_filter.mpr
    refine ⟨m,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩⟩
    · exact Nat.le_trans (Nat.succ_le_succ sub.length_le) len
    exact fun z mz => inside z (((sub.append (.refl [v])).cons₂ u).subset mz)
  have data := build_spec (valid_band ok u w) sub len inside
  obtain ⟨f,mf,h⟩ := long_walks ok wp central sites room enough data
  refine ⟨f,List.mem_flatMap.mpr ⟨(ys,execute I l u v ys),
    List.mem_map.mpr ⟨ys,guess,rfl⟩,?_⟩,h⟩
  rw [execute_spec]
  exact List.mem_map.mpr ⟨f,mf,rfl⟩

end Orienteering.Discount.Landmark
