import Orienteering.Integralize

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


abbrev Key (V : Type) := (V × V) × Nat

omit [DecidableEq V]

theorem keys_nodup (es : List (V × V)) : es.zipIdx.Nodup := by
  have aux (xs : List (Key V)) (h : (xs.map Prod.snd).Nodup) : xs.Nodup := by
    induction xs with
    | nil => exact .nil
    | cons e xs ih =>
      rw [List.map_cons,List.nodup_cons] at h
      exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map.mpr ⟨_,m,rfl⟩),ih h.2⟩
  apply aux
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' 1

theorem arc_sum (es : List (V × V)) (g : V × V → Rat) :
    total (fun e => g e.1) es.zipIdx = total g es := by
  have aux (xs : List (Key V)) : total (fun e => g e.1) xs = total g (xs.map Prod.fst) := by
    induction xs with
    | nil => rfl
    | cons e xs ih => rw [List.map_cons,total,total,ih]
  rw [aux,List.zipIdx_map_fst]

theorem arc_bill (es : List (V × V)) (bs : List (Block V)) (a : Rat) (g : V × V → Rat) :
    bill Prod.fst (fun e : Key V => g e.1) es.zipIdx bs (fun _ => a) =
      bill id g es bs (fun _ => a) := by
  have eq (b : Block V) : mass Prod.fst es.zipIdx (fun _ => a) b = mass id es (fun _ => a) b :=
    arc_sum es (fun e => a * crosses b e)
  unfold bill
  simp only [eq]
  exact congrArg (· + _) (arc_sum es (fun e => a * g e))

theorem arc_balance {a T : Rat} (eq : a*T = 1)
    (bal : ∀ m, demand es m = T * demand qs m) :
    Balance Prod.fst es.zipIdx [] qs (fun _ => a) := by
  refine ⟨fun m _ => ?_,by simp⟩
  unfold flux
  rw [arc_sum es (fun e => a * (bit (m e.1) - bit (m e.2))),total_scale]
  change a * demand es m = _
  rw [bal,← Rat.mul_assoc,eq,Rat.one_mul]

end Orienteering.Discount
