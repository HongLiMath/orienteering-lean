import Orienteering.CarveGridPoly

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

namespace Precision
open Poly

theorem monotone {Q J T : Nat} (q : Q ≤ M) (j : J ≤ M) (t : T ≤ M)
    (N m small large : Nat) :
    combinedBound N Q J T m small large ≤ combinedBound N M M M m small large := by
  have h := Nat.add_le_add (Nat.mul_le_mul_right N q) t
  have b := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N q)) (Nat.mul_le_mul_left 2 q)) j
  have flows := Nat.add_le_add (Nat.mul_le_mul_right (Growth.Completion.Restricted.cap N) b) (table_mono h N m)
  have c : changes N Q J small ≤ changes N M M small :=
    Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) b) (Nat.le_refl _)
  have z := Nat.add_le_add
    (Nat.mul_le_mul_right (Growth.Completion.Restricted.cap N) (Nat.mul_le_mul_right (ratio N large) c))
    (table_mono (Nat.add_le_add h (Nat.le_refl (ringEdges N small))) N m)
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) flows) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)))

def lineBound (M B K E q N : Nat) :=
  let m := ticks N M (4*B) E q
  limitCount N m * combinedBound N M M M m (4*B) (4*cash B K)

theorem lines_poly (M B K E q : Nat) : Poly (lineBound M B K E q) := by
  have h := ticks_poly M (4*B) E q
  have f := constant M
  exact (limit_poly h).times (combined_poly f f f h (4*B) (4*cash B K))

end Precision

end Orienteering.Discount.Carve
