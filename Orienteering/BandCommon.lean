import Orienteering.BandEnvelope

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V}

def mask (I : Instance V) (p : V → Rat) (zs : List V) (t : Rat) (u : V) :=
  zs.all (fun z => keep I p z t u && decide (I.d z u ≤ envelope I t))

def project (I : Instance V) (p : V → Rat) (x : V) (zs : List V) (t : Rat) (v : V) :=
  p (retract x (mask I p zs t) v)

def common (I : Instance V) (p : V → Rat) (x : V) (zs : List V) (t : Rat) (nn : 0 ≤ t) :=
  impose (focused I x (mask I p zs t)) (project I p x zs t) t nn zs

theorem profiles (I : Instance V) (p : V → Rat) (nn : 0 ≤ t) (zs : List V) :
    (impose I p t nn zs).vertices = I.vertices ∧ (impose I p t nn zs).w = I.w := by
  induction zs with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih => exact ih

theorem common_profiles (I : Instance V) (p : V → Rat) (x : V) (nn : 0 ≤ t) (zs : List V) :
    (common I p x zs t nn).vertices = I.vertices ∧
    (common I p x zs t nn).w = fun v => if mask I p zs t v then I.w v else 0 :=
  profiles (focused I x (mask I p zs t)) (project I p x zs t) nn zs

theorem common_expand [DecidableEq V] (I : Instance V) (p : V → Rat) (x : V)
    (nn : 0 ≤ t) (zs : List V) (e : V × V) :
    Gap.Realizable (common I p x zs t nn) (legal (project I p x zs t) zs t)
      I.vertices.length e :=
  realize (focused I x (mask I p zs t)) (project I p x zs t) nn zs e

theorem common_below (I : Instance V) (p : V → Rat) (x : V)
    (nn : 0 ≤ t) (zs : List V) (u v : V) :
    I.d (retract x (mask I p zs t) u) (retract x (mask I p zs t) v) ≤
      (common I p x zs t nn).d u v :=
  longer (focused I x (mask I p zs t)) (project I p x zs t) nn zs u v

theorem project_lip (nn : 0 ≤ t) (l : ∀ u v, p v - p u ≤ I.d u v) (u v : V) :
    project I p x zs t v - project I p x zs t u ≤ (common I p x zs t nn).d u v :=
  Rat.le_trans (l _ _) (common_below I p x nn zs u v)

theorem fixed (m : mask I p zs t v) : retract x (mask I p zs t) v = v := if_pos m

theorem near_each (nn : 0 ≤ t) (root : mask I p zs t x)
    (keepZ : mask I p zs t z) (mem : z ∈ zs)
    (h : close (project I p x zs t) z t v) : (common I p x zs t nn).d z v ≤ 500*t := by
  let q := project I p x zs t
  let w := retract x (mask I p zs t) v
  obtain ⟨l,r⟩ : q z - 5*t ≤ q v ∧ q v ≤ q z + 5*t := of_decide_eq_true h
  have legal' : legal q zs t (z,v) := short_edge q zs t (by grind) (by grind)
  rw [common,unchanged _ nn legal']
  change I.d (retract x (mask I p zs t) z) w ≤ _
  rw [fixed keepZ]
  have m : mask I p zs t w := by
    by_cases ok : mask I p zs t v
    · unfold w; rw [fixed ok]; exact ok
    unfold w retract; rw [if_neg ok]; exact root
  have test : keep I p z t w := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp m z mem)).1
  have hz : q z = p z := congrArg p (fixed keepZ)
  rw [hz] at l r
  have near : close p z t w := decide_eq_true ⟨l,r⟩
  simpa [keep,near] using test

end Orienteering.Discount.Carve.Band.Boundary
