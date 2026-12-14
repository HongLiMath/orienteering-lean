import Orienteering.BandGenerateRows

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

def limit (k n : Nat) :=
  n*(n*4+4)+1 + wordCost (n*n) k + perSheet k n + (n*n*(perSheet k n+2)+1) + 8

theorem prepare_work (I : Instance V) (x y : V) (k : Nat) :
    (prepare I x y k).work ≤ limit k I.vertices.length := by
  have p := product_eq Prod.mk I.vertices I.vertices
  have out : (productRows Prod.mk I.vertices I.vertices).out = pairsOf I.vertices I.vertices :=
    p.1
  have eq := enumerate_eq (pairsOf I.vertices I.vertices) k
  have ss : (enumerate (pairsOf I.vertices I.vertices) k).out = choices I k := eq.1
  have cost := eq.2
  rw [pairs_size] at cost
  have rest := walk_work (sheet (choices I k)) (pairsOf I.vertices I.vertices)
    (fun e _ => (sheet_eq I e k).2)
  rw [pairs_size] at rest
  simp only [prepare,out,ss,p.2,limit]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) cost)
      (sheet_eq I (x,y) k).2) rest) (Nat.le_refl _)

theorem limit_poly (k : Nat) : Poly (limit k) := by
  have base := (input.times ((input.times (constant 4)).plus (constant 4))).plus (constant 1)
  have more := ((input.times input).times ((sheet_poly k).plus (constant 2))).plus (constant 1)
  exact (((base.plus (word_poly (input.times input) k)).plus (sheet_poly k)).plus more).plus
    (constant 8)

variable [DecidableEq V]

def useTables (I : Instance V) (a : V) (R : Rat) (x y : V) (T : Tables V) :=
  let m := ticks I.vertices.length
  let t := beta R
  let M := Whole.disk I x t
  let J := focused I x M
  let main := (T.full.flatMap fun ds =>
    let B := mark x y x y ds
    Shared.pricesFor J x B (Whole.zoneOf M B) ds m
      (Shared.full I x y M (m+1) ds)).map (tidy x y)
  let inner := if pos : 0 < R then
    let nn := (beta_small pos).1
    (T.inner.flatMap fun (e,rows) =>
      let J := common I (I.d a) x [e.1,e.2] t nn
      rows.flatMap fun ds =>
        let B := mark x y e.1 e.2 ds
        Shared.pricesFor J x B (channel I (I.d a) e.1 e.2 t B) ds m
          (Shared.interior I a x y e.1 e.2 t nn (m+1) ds)).map (tidy x y)
    else []
  main ++ inner

theorem use_eq (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    useTables I a R x y (prepare I x y k).out = Whole.schedule I a R x y k := by
  rw [prepare_eq,← Shared.combined_eq,Shared.combined,Shared.mainTable,Shared.innerTable,useTables]
  simp only [List.flatMap_map]

theorem schedule_bound (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a : V) (R : Rat) (x y : V),
      useTables I a R x y (prepare I x y k).out = Whole.schedule I a R x y k ∧
      (prepare I x y k).work ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := limit_poly k
  exact ⟨C,d,fun _ _ I a R x y => ⟨use_eq I a R x y k,
    Nat.le_trans (prepare_work I x y k) (h _)⟩⟩

end Generate

end Orienteering.Discount.Carve.Band.Boundary
