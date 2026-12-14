import Orienteering.LandmarkUnpaid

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

variable {jobs : List (Group V)} {walks : Group V → Pairs V} {cover : List V}


/-- The price bound pays for the single chain through u. All other
landmark chains are accounted for by the actual tour through the
landmarks. In particular, the time term is independent of their number. -/
theorem bonus_or_pack (pos : 0 ≤ lam) (tp : 0 ≤ t) (u : V)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Batch.Margin I jobs walks pins ρ) (k : Nat) :
    let fs := (run I A lam).periods
    Batch.missed I fs jobs walks ≤ bonus pins u (increments fs) +
      2*(((k+1:Nat):Rat)*t) ∨ Batch.Many I fs jobs walks pins ρ k := by
  let fs := (run I A lam).periods
  let exc := Batch.exceptions I fs jobs walks pins
  have inc : exc ⊆ increments fs := fun _ m => (List.mem_filter.mp m).1
  have nesting : Nested exc := fun _ a _ b => laminar (record I A pos).1 _ (inc a) _ (inc b)
  obtain ⟨vs,pack,sub,apart,hit,len⟩ := Batch.pack_cover I nesting (fun _ k => Batch.inhabited (inc k))
  by_cases count : k < pack.length
  · exact Or.inr ⟨pack,count,apart,fun _ m => margin.wide (sub m)⟩
  have le : (u::vs).length ≤ k+1 := by rw [List.length_cons]; omega
  exact Or.inl (Rat.le_trans (short_cover pos tp u merged hit)
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) tp) (by decide))))

def jobOf (Z : Zone V) : Group V := ⟨Z,[]⟩

theorem job_table (I : Instance V) (fs : List (Frame V)) (Z : Zone V) :
    Batch.table I fs (jobOf Z) = table I Z fs := by
  simp [Batch.table,Zone.pool,eligible,jobOf,free,table]

theorem single_loss (I : Instance V) (fs : List (Frame V)) (Z : Zone V) (es : Pairs V) :
    objective (metric I) (table I Z fs) 1 es ≤
      objective (metric I) (increments fs) 1 es +
        Batch.missed I fs [jobOf Z] (fun _ => es) := by
  have h := Batch.compare_total I fs [jobOf Z] (fun _ => es)
  rw [total,total,Rat.add_zero,job_table,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  exact h

end Orienteering.Discount.Landmark
