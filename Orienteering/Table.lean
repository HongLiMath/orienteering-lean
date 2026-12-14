import Orienteering.Bounds

/-! Section 8. A finite implementation of the rounded table. We store
paths explicitly, and scan the cells after processing each arc. This
simplifies the proof at the expense of polynomial overhead. -/

namespace Orienteering
namespace DP

structure Arc (V : Type) where
  src : Nat
  dst : Nat
  emit : List V
  credit : Rat
  cost : Rat
  units : Nat

structure Entry (V : Type) where
  node : Nat
  path : List V
  credit : Rat
  cost : Rat
  units : Nat
  steps : Nat

/-- Nodes are numbered from 0 through sink. The schedule is in reverse
processing order, so the recursive call handles all earlier arcs first.
Costs and credits are in the original metric units. -/
structure Graph (V : Type) where
  sink : Nat
  cap : Nat
  unit : Rat
  initial : Rat
  edges : List (Arc V)

variable {V : Type}

def start (g : Graph V) : Entry V := ⟨0, [], g.initial, 0, 0, 0⟩

def push (p : Entry V) (e : Arc V) : Entry V :=
  ⟨e.dst, p.path ++ e.emit, p.credit + e.credit,
   p.cost + e.cost, p.units + e.units, p.steps + 1⟩

abbrev Key := Nat × Nat

def key (p : Entry V) : Key := (p.node, p.units)

def choose (k : Key) : List (Entry V) → Option (Entry V)
  | [] => none
  | p :: ps =>
    let prev := choose k ps
    if key p = k then
      match prev with
      | none => some p
      | some q => if q.credit ≤ p.credit then some p else some q
    else prev

theorem choose_sound (k : Key) (ps : List (Entry V)) (q : Entry V)
    (hq : choose k ps = some q) : q ∈ ps ∧ key q = k := by
  induction ps generalizing q with
  | nil => simp [choose] at hq
  | cons p ps ih =>
    rw [choose] at hq
    simp only [List.mem_cons]
    split at hq
    · cases h : choose k ps with
      | none => simp [h] at hq; grind
      | some prev =>
        have := ih prev h
        simp only [h] at hq
        split at hq <;> grind
    · have := ih q hq
      grind

theorem choose_complete (k : Key) (ps : List (Entry V)) (p : Entry V)
    (hp : p ∈ ps) (hk : key p = k) :
    ∃ q, choose k ps = some q ∧ p.credit ≤ q.credit := by
  induction ps with
  | nil => simp at hp
  | cons v vs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst v
      simp only [choose, if_pos hk]
      cases he : choose k vs with
      | none => exact ⟨p, rfl, Rat.le_refl⟩
      | some q =>
        dsimp
        split
        · exact ⟨p, rfl, Rat.le_refl⟩
        · exact ⟨q, rfl, by grind⟩
    · obtain ⟨q, he, hq⟩ := ih h
      simp only [choose, he]
      split
      · split
        · exact ⟨v, rfl, by grind⟩
        · exact ⟨q, rfl, hq⟩
      · exact ⟨q, rfl, hq⟩

def keys (g : Graph V) : List Key :=
  (List.range (g.sink + 1)).flatMap fun v =>
    (List.range (g.cap + 1)).map (fun j => (v, j))

def trim (g : Graph V) (ps : List (Entry V)) : List (Entry V) :=
  (keys g).filterMap (fun k => choose k ps)

theorem trim_sound (g : Graph V) {ps : List (Entry V)} {p : Entry V}
    (hp : p ∈ trim g ps) : p ∈ ps := by
  obtain ⟨k, _, h⟩ := List.mem_filterMap.mp hp
  exact (choose_sound k ps p h).1

theorem trim_complete (g : Graph V) {ps : List (Entry V)} {p : Entry V}
    (hp : p ∈ ps) (hn : p.node ≤ g.sink) (hc : p.units ≤ g.cap) :
    ∃ q ∈ trim g ps, q.node = p.node ∧ q.units = p.units ∧ p.credit ≤ q.credit := by
  have hk : key p ∈ keys g :=
    List.mem_flatMap.mpr ⟨p.node, List.mem_range.mpr (Nat.lt_succ_of_le hn),
      List.mem_map.mpr ⟨p.units, List.mem_range.mpr (Nat.lt_succ_of_le hc), rfl⟩⟩
  obtain ⟨q, he, hq⟩ := choose_complete (key p) ps p hp rfl
  have heq := (choose_sound _ _ _ he).2
  exact ⟨q, List.mem_filterMap.mpr ⟨key p, hk, he⟩,
    congrArg Prod.fst heq, congrArg Prod.snd heq, hq⟩

def expand (e : Arc V) (ps : List (Entry V)) :=
  ps ++ (ps.filter (fun p => decide (p.node = e.src))).map (fun p => push p e)

def table (g : Graph V) : List (Arc V) → List (Entry V)
  | [] => [start g]
  | e :: es => trim g (expand e (table g es))

/-- Unpruned semantics. Each transition either skips the current arc or
takes it from the matching source. This definition mentions no DP table. -/
inductive Run (g : Graph V) : List (Arc V) → Entry V → Prop where
  | init : Run g [] (start g)
  | skip {es p} (e : Arc V) : Run g es p → Run g (e :: es) p
  | take {es p} (e : Arc V) :
      Run g es p → p.node = e.src → Run g (e :: es) (push p e)

theorem table_sound (g : Graph V) (es : List (Arc V)) (p : Entry V)
    (hp : p ∈ table g es) : Run g es p := by
  induction es generalizing p with
  | nil =>
    simp only [table, List.mem_singleton] at hp
    subst p; exact .init
  | cons e es ih =>
    rcases List.mem_append.mp (trim_sound g hp) with h | h
    · exact .skip e (ih p h)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨hmem, hsrc⟩ := List.mem_filter.mp hq
      exact .take e (ih q hmem) (of_decide_eq_true hsrc)

theorem table_complete (g : Graph V) {es : List (Arc V)} {p : Entry V}
    (hr : Run g es p) (hn : ∀ e ∈ es, e.dst ≤ g.sink) (hc : p.units ≤ g.cap) :
    ∃ q ∈ table g es, q.node = p.node ∧ q.units = p.units ∧ p.credit ≤ q.credit := by
  induction hr with
  | init => exact ⟨start g, .head _, rfl, rfl, Rat.le_refl⟩
  | @skip es p e run ih =>
    have hnode : p.node ≤ g.sink := by
      have htail := (List.forall_mem_cons.mp hn).2
      clear hn ih hc
      induction run with
      | init => exact Nat.zero_le _
      | skip _ _ ih' => exact ih' (List.forall_mem_cons.mp htail).2
      | take _ _ _ _ => exact (List.forall_mem_cons.mp htail).1
    obtain ⟨q, hq, hnode', hcost, hw⟩ := ih (List.forall_mem_cons.mp hn).2 hc
    have hmem : q ∈ expand e (table g es) := List.mem_append.mpr (.inl hq)
    obtain ⟨v, hv, hvn, hvc, hvw⟩ :=
      trim_complete g hmem (hnode' ▸ hnode) (hcost ▸ hc)
    exact ⟨v, hv, hvn.trans hnode', hvc.trans hcost, Rat.le_trans hw hvw⟩
  | @take es p e run hsrc ih =>
    have hc' : p.units ≤ g.cap := Nat.le_trans (Nat.le_add_right _ e.units) hc
    obtain ⟨q, hq, hnq, hcq, hw⟩ := ih (List.forall_mem_cons.mp hn).2 hc'
    have hmem : push q e ∈ expand e (table g es) :=
      List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true (hnq.trans hsrc)⟩, rfl⟩))
    have eq : (push q e).units = (push p e).units := by simp [push, hcq]
    obtain ⟨v, hv, hvn, hvc, hvw⟩ :=
      trim_complete g hmem (List.forall_mem_cons.mp hn).1 (eq ▸ hc)
    refine ⟨v, hv, hvn, hvc.trans eq, Rat.le_trans ?_ hvw⟩
    simp only [push]
    grind

end DP
end Orienteering
