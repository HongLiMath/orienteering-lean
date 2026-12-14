import Orienteering.Rounding

/-! Explicit bounds for the list implementation of the rounded table.
These count entry inspections and payload sizes. Rational arithmetic and
the time needed to construct the graph are outside these counts. -/

namespace Orienteering.DP
variable {V : Type}

def cells (g : Graph V) := (g.sink + 1) * (g.cap + 1)

theorem key_count (g : Graph V) : (keys g).length ≤ cells g := by
  unfold keys cells
  have h : ∀ v ∈ List.range (g.sink + 1),
      ((List.range (g.cap + 1)).map (fun j => (v, j))).length ≤ g.cap + 1 := by simp
  simpa only [List.length_range] using flat_bound
    (f := fun v => (List.range (g.cap + 1)).map (fun j => (v,j))) h

theorem expansion_bound (e : Arc V) (ps : List (Entry V)) :
    (expand e ps).length ≤ ps.length + ps.length := by
  unfold expand
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add_left (List.length_filter_le _ ps) _

/-- One pass over the old table for eligibility, then one scan of the
expanded candidates per key. Each recursive call to choose examines one
list cell. Count these scans even if a data structure can avoid them. -/
def inspections (g : Graph V) : List (Arc V) → Nat
  | [] => 0
  | e :: es =>
    let old := table g es
    inspections g es + (old.length + (keys g).length * (expand e old).length)

theorem inspections_le (g : Graph V) (es : List (Arc V)) :
    inspections g es ≤ es.length * (cells g + cells g * (cells g + cells g)) := by
  induction es with
  | nil => simp [inspections]
  | cons e es ih =>
    rw [inspections, List.length_cons, Nat.succ_mul]
    have hold : (table g es).length ≤ cells g := table_size g es
    have hnew := Nat.le_trans (expansion_bound e (table g es)) (Nat.add_le_add hold hold)
    exact Nat.add_le_add ih (Nat.add_le_add hold (Nat.mul_le_mul (key_count g) hnew))

def allScans (g : Graph V) : Nat :=
  inspections g g.edges + (g.cap + 1) * (table g g.edges).length

theorem allScans_le (g : Graph V) :
    allScans g ≤ g.edges.length * (cells g + cells g * (cells g + cells g)) +
      (g.cap + 1) * cells g :=
  Nat.add_le_add (inspections_le g _) (Nat.mul_le_mul_left _ (table_size g _))

def payload : List (Arc V) → Nat
  | [] => 0
  | e :: es => e.emit.length + payload es

theorem run_size {g : Graph V} {p : Entry V} {es : List (Arc V)}
    (h : Run g es p) : p.path.length ≤ payload es ∧ p.steps ≤ es.length := by
  induction h with
  | init => simp [start, payload]
  | skip _ _ ih => simp only [payload, List.length_cons]; omega
  | take _ _ _ ih => simp only [push, payload, List.length_cons, List.length_append]; omega

theorem stored_path_size (g : Graph V) (es : List (Arc V)) (p : Entry V)
    (h : p ∈ table g es) : p.path.length ≤ payload es :=
  (run_size (table_sound g es p h)).1

end Orienteering.DP
