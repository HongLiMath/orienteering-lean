import Orienteering.PivotLimits

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {bs : List (Block V)} {b : Block V} {W : Type} [DecidableEq W] {ports : E → W × W}

omit [DecidableEq E] [DecidableEq V] [DecidableEq W]


/-- Base arc costs account for every crossing. The penalty restores the
prices of crossings beyond the first two. -/
def penalty (b : Block V) (m : Rat) := if m ≤ 2 then 0 else b.weight * (m - 2)

def bill (ends : E → V × V) (f : E → Rat) (es : List E) (bs : List (Block V)) (w : E → Rat) :=
  total (fun e => w e * f e) es + total (fun b => penalty b (mass ends es w b)) bs

def rate (ends : E → V × V) (f : E → Rat) (es : List E) (bs : List (Block V)) (w d : E → Rat) :=
  total (fun e => d e * f e) es +
  total (fun b => if mass ends es w b ≤ 2 then 0 else b.weight * mass ends es d b) bs

theorem bill_advance (f : E → Rat) (safe : Limit.safe (limits ends es bs w d) t) :
    bill ends f es bs (advance w d t) = bill ends f es bs w + t * rate ends f es bs w d := by
  have base : total (fun e => advance w d t e * f e) es =
      total (fun e => w e * f e) es + t * total (fun e => d e * f e) es := by
    unfold advance
    clear safe
    induction es <;> simp only [total] <;> grind
  have aux : ∀ ls : List (Block V), ls ⊆ bs →
      total (fun b => penalty b (mass ends es (advance w d t) b)) ls =
      total (fun b => penalty b (mass ends es w b)) ls +
      t * total (fun b => if mass ends es w b ≤ 2 then 0 else b.weight * mass ends es d b) ls := by
    intro ls
    induction ls with
    | nil => intro; simp only [total]; grind
    | cons b ls ih =>
      intro sub
      have side := safe_side safe (sub (List.mem_cons_self (a := b)))
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      have one : penalty b (mass ends es (advance w d t) b) = penalty b (mass ends es w b) +
          t * (if mass ends es w b ≤ 2 then 0 else b.weight * mass ends es d b) := by
        have eq := mass_advance ends es w d t b
        unfold penalty
        clear tail ih base safe
        split at side
        · next le => rw [if_pos side,if_pos le,if_pos le]; grind
        next gt =>
          rw [if_neg gt,if_neg gt]
          split
          · next le =>
            have h := Rat.le_antisymm side le
            rw [← h] at eq
            grind
          grind
      simp only [total,one,tail]
      grind
  unfold bill rate
  rw [base,aux bs (fun _ m => m)]
  grind

def reverseRate (d : E → Rat) (e : E) := -d e

theorem rate_reverse (ends : E → V × V) (f : E → Rat) (es : List E)
    (bs : List (Block V)) (w d : E → Rat) :
    rate ends f es bs w (reverseRate d) = -rate ends f es bs w d := by
  have base : total (fun e => reverseRate d e * f e) es =
      -total (fun e => d e * f e) es := by
    unfold reverseRate
    induction es <;> simp only [total] <;> grind
  have neg (b : Block V) : mass ends es (reverseRate d) b = -mass ends es d b := by
    unfold mass reverseRate
    clear base
    induction es <;> simp only [total] <;> grind
  unfold rate
  induction bs with
  | nil => simp only [total]; grind
  | cons b bs ih => simp only [total,neg] at ih ⊢; split <;> grind

end Orienteering.Discount
