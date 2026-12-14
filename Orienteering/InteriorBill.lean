import Orienteering.ZonePaths

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


open Prune
variable {rows : V → List (Atom V)}

theorem price_table (h : History I A lam fs s) (g : Region V → Rat) :
    total (fun b => g (accepts b.mask) * b.weight) (increments fs) = prices fs g := by
  induction h with
  | beginRun => rfl
  | @event fs s o prev ok ih =>
    have pos := delay prev.sound ok
    rw [increments,List.flatMap_append,List.flatMap_singleton,total_append,prices_next]
    unfold increments at ih
    rw [ih]
    apply congrArg
    change total _ (s.roots.map (piece s o.1)) = _
    unfold period
    generalize s.roots = rs
    induction rs with
    | nil => rfl
    | cons a rs step =>
      rw [List.map_cons,total,total,step]
      have same : accepts (piece s o.1 a).mask = s.cell a := by
        funext v; simp [piece,accepts,Growth.State.cell]
      have nn : 0 ≤ s.increase o.1 a := by unfold Growth.State.increase; split <;> grind
      rw [same]
      simp only [piece,nonnegative,if_pos nn]

omit [DecidableEq V] in
theorem count_load (b : Block V) (es : List (V × V)) :
    Path.count (accepts b.mask) es = load b es := by
  apply congr_total
  intro e _
  simp only [Path.indicator,accepts,crosses]
  split <;> split <;> grind

theorem interior_price (h : History I A lam fs s) (ledger : Ledger I A lam fs s rows)
    (es : List (V × V)) :
    objective (metric I) (increments fs) 1 es = Path.inside I.d (I.vertices.flatMap rows) es := by
  let g (D : Region V) := if 2 ≤ Path.count D es then Path.count D es - 2 else 0
  have first : residual (metric I) (increments fs) = Path.unpaid I.d (I.vertices.flatMap rows) := by
    funext e
    obtain ⟨u,v⟩ := e
    unfold residual Path.unpaid
    rw [incremental_price h,ledger.load_eq]
    rfl
  have last : total (fun b => penalty b (load b es)) (increments fs) = prices fs g := by
    rw [← price_table h]
    apply congr_total
    intro b _
    unfold g penalty
    rw [count_load]
    split
    · next le =>
      split
      · next ge => rw [Rat.le_antisymm le ge]; grind
      grind
    split <;> grind
  rw [← due_eq,due,Path.inside,last,first,← ledger.measure]
  apply congrArg
  apply congr_total
  intro a _
  unfold g Path.extra
  split <;> grind

theorem interior_slack (h : History I A lam fs s) (ledger : Ledger I A lam fs s rows)
    {xs : List V} (sub : es.Sublist (Path.steps x y xs)) :
    objective (metric I) (increments fs) 1 es ≤ Path.slack I.d (I.vertices.flatMap rows) x y xs := by
  rw [interior_price h ledger]
  apply Path.interior_le _ _ sub
  rintro ⟨u,v⟩ _
  rw [ledger.load_eq]
  exact h.feasible u v

end Orienteering.Discount
