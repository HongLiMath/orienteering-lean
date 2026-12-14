import Orienteering.LandmarkMenu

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


def EveryPrice (J : Instance V) [DecidableEq V] (x u v : V) (xs ys : List V) (w : Rat)
    (m n k : Nat) :=
  ∀ (A : V → Bool), A x → ∀ lam, 0 ≤ lam →
    let pins := route u v ys
    let r := base J A lam u w
    ∃ f, (ys,f) ∈ menu J r u v w n k ∧
      Rich J (setting J r u w pins) pins (steps u v xs) ((m:Rat)*w) f

/-- The choices of representatives and landmarks precede the choice of
the multiplier, and may be used unchanged at both ends of every grid
range. Only the selected member of the resulting menu may vary. -/
theorem strip_long (pw : Loops.WithinStrip I a R x y o)
    (seg : (route u v xs).Sublist (route x y o)) (nn : 0 ≤ R) (wp : 0 < w) (room : R ≤ w)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ w)
    (many : 100*m ≤ n) (large : (scale m n:Rat)*w ≤ (k:Rat)*t)
    (heavy : Refine.Heavy I k t u (xs++[v])) :
    ∃ points ∈ words I.vertices 418, ∃ ys ∈ Refine.landmarks I k,
      ys.Sublist xs ∧ (∀ z ∈ route x y o, filterAt I x u w points z) ∧
      EveryPrice (screen I x u w points) x u v xs ys w m n k := by
  have member : u ∈ route x y o := seg.subset (.head _)
  obtain ⟨ps,listed,keep,net⟩ := screen_guess pw nn room member
  obtain ⟨ys,j,sub,dist⟩ := heavy_order heavy
  refine ⟨ps,listed,ys,j,sub,keep,?_⟩
  let J := screen I x u w ps
  have segKeep (z : V) (mem : z ∈ route u v xs) := keep _ (seg.subset mem)
  have centralJ (z : V) (mem : z ∈ route u v xs) : J.d u z ≤ w := by
    rw [screen_metric (keep u member) (segKeep z mem)]
    exact central z mem
  have lengthJ : total (metric J) (requests u v ys) = total (metric I) (requests u v ys) :=
    screen_length (fun z mem => segKeep z (((sub.append (.refl [v])).cons₂ u).subset mem))
  have delta : (scale m n:Rat)*w ≤ total (metric J) (requests u v ys) :=
    by rw [lengthJ]; exact Rat.le_trans large dist
  have length := segment_size (I := I) pw.once seg
  have count : ys.length + 1 ≤ Grid.size J := Nat.le_trans (Nat.succ_le_succ sub.length_le) length
  have pay : 100*((m:Rat)*w) ≤ (n:Rat)*w := by
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr many) (Rat.le_of_lt wp)
    rw [Rat.natCast_mul] at h; grind
  intro A fixed lam pos
  have ok := valid_screen fixed pos (Rat.le_of_lt wp) I u ps
  have cost := enough_scale (Rat.le_of_lt wp) (word_length listed)
    (centralJ v (by simp [route])) count delta A lam
  exact menu_entry ok wp centralJ net pay cost sub length j

end Orienteering.Discount.Landmark
