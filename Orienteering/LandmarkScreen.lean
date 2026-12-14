import Orienteering.LandmarkNet

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)

open Prune.Path (steps steps_split)
variable {r : Settings V} {xs ys zs : List V}

open Grid (pairs)
open Loops (retract focused retract_first)
variable {a : V} {w R low : Rat} {points : List V}

open Loops.Accuracy (extent)
variable {o : List V} {J : Instance V}


def filterAt (I : Instance V) (x u : V) (w : Rat) (points : List V) (v : V) :=
  retain I u w points v && decide (I.d x v ≤ extent I w)

def screen (I : Instance V) (x u : V) (w : Rat) (points : List V) :=
  focused I x (filterAt I x u w points)

theorem screen_metric (first : filterAt I x u w points y) (last : filterAt I x u w points z) :
    (screen I x u w points).d y z = I.d y z := by
  change I.d (retract _ _ _) (retract _ _ _) = _
  simp only [retract,first,last,if_true]

theorem screen_net (keep : ∀ v ∈ xs, filterAt I x u w points v) (start : x ∈ xs)
    (center : u ∈ xs) (sub : points ⊆ xs) (net : Net (restrictTo I u w points) u w points) :
    Net (screen I x u w points) u w points := by
  intro y close
  let p := filterAt I x u w points
  let z := retract x p y
  have kept : p z := by
    unfold z retract
    split
    · assumption
    exact keep x start
  have old (a : V) (m : a ∈ xs) :
      (screen I x u w points).d a y = (restrictTo I u w points).d a z := by
    rw [same_dist (Bool.and_eq_true_iff.mp (keep a m)).1 (Bool.and_eq_true_iff.mp kept).1]
    change I.d (retract x p a) z = I.d a z
    rw [retract,if_pos (show p a from keep a m)]
  rw [old u center] at close
  obtain ⟨b,m,d⟩ := net z close
  exact ⟨b,m,by rw [old b (sub m)]; exact d⟩

theorem in_range [DecidableEq V] (pw : Loops.WithinStrip I a R x y o)
    (nn : 0 ≤ R) (room : R ≤ w) (m : v ∈ route x y o) :
    I.d x v ≤ extent I w := by
  have sz := (Strip.small_bound nn pw.limited pw.small).2
  rw [Strip.route_length] at sz
  have count : (route x y o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ pw.once (fun _ _ => I.complete _))
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (show 0 ≤ 12*R by grind)
  have more := Rat.mul_le_mul_of_nonneg_left room (Rat.natCast_nonneg (a := Grid.size I))
  have := Loops.near_start I x y o v m
  unfold extent
  grind

theorem screen_guess [DecidableEq V] (pw : Loops.WithinStrip I a R x y o)
    (nn : 0 ≤ R) (room : R ≤ w) (center : u ∈ route x y o) :
    ∃ points ∈ words I.vertices 418,
      (∀ v ∈ route x y o, filterAt I x u w points v) ∧
      Net (screen I x u w points) u w points := by
  obtain ⟨ps,m,sub,k,net⟩ := net_guess pw.limited nn room center
  have keep (v : V) (h : v ∈ route x y o) : filterAt I x u w ps v :=
    Bool.and_eq_true_iff.mpr ⟨k v h,decide_eq_true (in_range pw nn room h)⟩
  exact ⟨ps,m,keep,screen_net keep (.head _) center sub net⟩

end Orienteering.Discount.Landmark
