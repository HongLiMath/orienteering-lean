import Orienteering.BandIntegrated

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
open Refine

/-- Enumerate both ends of the window, every short list of reversed
deviations and every deletion rule. The outer endpoints x,y stay fixed. -/
def table (I : Instance V) (a x y : V) (t : Rat) (nn : 0 ≤ t)
    (lam : Rat) (h k : Nat) : List (List V) :=
  (pairsOf I.vertices I.vertices).flatMap fun e =>
    (demands I e.1 e.2 k).flatMap (row I a x y e.1 e.2 t nn lam h)

theorem row_le (I : Instance V) (a x y u v : V) (nn : 0 ≤ t) (pos : 0 ≤ lam)
    (h : Nat) (ds : List (V × V)) :
    (row I a x y u v t nn lam h ds).length ≤ 3*I.vertices.length*I.vertices.length := by
  unfold row
  dsimp only
  split
  · exact menu_bound I _ x y _ nn _ _ (mark_start ..) pos
  exact Nat.zero_le _

def size (k n : Nat) := (n*n)*(Refine.listBound (n*n) k * (3*n*n))

theorem table_le (I : Instance V) (a x y : V) (nn : 0 ≤ t) (pos : 0 ≤ lam)
    (h k : Nat) :
    (table I a x y t nn lam h k).length ≤ size k I.vertices.length := by
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
  intro e _
  exact Nat.le_trans (flat_size (fun ds _ => row_le I a x y e.1 e.2 nn pos h ds))
    (Nat.mul_le_mul_right _ (demand_count I e.1 e.2 k))

theorem uniform_table (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V)
      (a x y : V) (t lam : Rat) (nn : 0 ≤ t) (h : Nat), 0 ≤ lam →
      (table I a x y t nn lam h k).length ≤ C*(I.vertices.length+1)^d := by
  have poly : Poly (size k) :=
    (Poly.input.times Poly.input).times ((Refine.list_poly (Poly.input.times Poly.input) k).times
      (((Poly.constant 3).times Poly.input).times Poly.input))
  obtain ⟨C,d,p⟩ := poly
  exact ⟨C,d,fun _ _ I a x y _ _ nn h pos => Nat.le_trans
    (table_le I a x y nn pos h k) (p _)⟩

theorem Interior.all_rows (d : Interior I a x y u v R t xs ys) (nn : 0 ≤ t)
    (rp : 0 < R) (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) (count : qs.length ≤ k) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    ∀ lam h, 0 ≤ lam → 0 < h →
      let H := arcs (solve J x B lam Z ds h)
      let E := expense J Z (Growth.run J B lam).periods ds u v ys h
      Covered I a x y xs J B lam H (Transport.span I qs) (2*E + 1010*t)
        (table I a x y t nn lam h k) := by
  intro J ds B Z l m pos good H E
  apply (d.row_covers nn pos good rp nd lim sel).more
  intro w member
  exact List.mem_flatMap.mpr ⟨(u,v),pairs_mem.mpr ⟨I.complete u,I.complete v⟩,
    List.mem_flatMap.mpr ⟨ds,(Band.listed I u v count).2,member⟩⟩

end Orienteering.Discount.Carve.Band.Boundary
