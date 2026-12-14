import Orienteering.BitsPrices
import Orienteering.Pivot

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

theorem Scale.total (h : ∀ e ∈ es, Scale D b (f e)) :
    Scale D (b+es.length) (DP.total f es) := by
  induction es with
  | nil => exact Scale.zero ..
  | cons e es ih =>
    obtain ⟨a,l⟩ := List.forall_mem_cons.mp h
    rw [DP.total,List.length_cons,← Nat.add_assoc]
    exact (a.mono (Nat.le_add_right ..)).add (ih l)

theorem Size.total (h : ∀ e ∈ es, Size b (f e)) :
    Size ((b+1)*es.length) (DP.total f es) := by
  induction es with
  | nil => exact Size.zero _
  | cons e es ih =>
    obtain ⟨a,l⟩ := List.forall_mem_cons.mp h
    rw [DP.total,List.length_cons,Nat.mul_succ]
    exact (a.add (ih l)).mono (by omega)

theorem Scale.mul_int (h : Scale D b x) (i : Scale 1 c y) : Scale D (b+c) (x*y) := by
  simpa only [Nat.mul_one] using h.mul i

theorem crossing (q : Block V) (e : V × V) : Scale 1 0 (crosses q e) := by
  unfold crosses
  split
  · exact Scale.zero ..
  · exact Scale.one (by decide)

theorem balance [DecidableEq V] (v : V) (e : V × V) : Scale 1 1 (divergence v e) := by
  unfold divergence
  apply Scale.sub (b := 0) <;> split
  all_goals first | exact Scale.zero .. | exact Scale.one (by decide)

theorem total_mass (ends : E → V × V) (q : Block V)
    (h : ∀ e ∈ es, Scale D b (w e)) : Scale D (b+es.length) (mass ends es w q) :=
  Scale.total fun e m => (h e m).mul_int (crossing ..)

theorem total_net [DecidableEq V] (ends : E → V × V) (v : V)
    (h : ∀ e ∈ es, Scale D b (w e)) : Scale D (b+1+es.length) (net ends es w v) :=
  Scale.total fun e m => (h e m).mul_int (balance ..)

end Orienteering.Bits
