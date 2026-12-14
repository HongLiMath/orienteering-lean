import Orienteering.GrowthDual
import Orienteering.GrowthPrune
import Orienteering.Ordinary

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


theorem History.cold (h : History I A lam fs s) (z : V) (idle : ¬ s.active z) :
    Rule fs (s.cell z) := by
  induction h with
  | beginRun => exact (idle (I.complete z)).elim
  | @event fs s o prev ok ih =>
    rw [rule_next]
    obtain ⟨t,e⟩ := o
    cases e with
    | deactivate x =>
      change ¬ s.rep z ∈ s.live.filter (· != s.rep x) at idle
      by_cases eq : s.rep z = s.rep x
      · right
        refine ⟨x,rfl,?_⟩
        change s.cell z = s.cell x
        funext w; simp only [State.cell,eq]
      left
      exact ih (fun live => idle (List.mem_filter.mpr ⟨live,by simp [eq]⟩))
    | join x y =>
      simp [step,change,State.merge,State.advance,State.active] at idle
      have ne : s.rep z ≠ s.rep x ∧ s.rep z ≠ s.rep y := by grind
      have notLive : ¬ s.active z := by unfold State.active; grind
      have eq : (step I s (t,.join x y)).cell z = s.cell z := by
        funext u
        simp [step,change,State.merge,State.cell,State.advance]
        grind
      rw [eq]
      exact .inl (ih notLive)

structure Snapshot (I : Instance V) (A : V → Bool) (fs : List (Frame V)) (s : State V)
    (f : Frame V) : Prop where
  sound : Sound I A f.before
  delay : 0 ≤ f.move.1
  member : ∀ x, Block fs s (f.before.cell x)
  cold : ∀ z, ¬ f.before.active z → Rule fs (f.before.cell z)

theorem History.snapshot (h : History I A lam fs s) {f : Frame V} (m : f ∈ fs) :
    Snapshot I A fs s f := by
  induction h with
  | beginRun => contradiction
  | @event fs s o prev ok ih =>
    rcases List.mem_append.mp m with old | here
    · have q := ih old
      exact ⟨q.sound,q.delay,fun z => block_old _ (q.member z),
        fun z no => (rule_next ..).mpr (.inl (q.cold z no))⟩
    · have eq := List.eq_of_mem_singleton here
      subst f
      exact ⟨prev.sound,delay prev.sound ok,fun z => block_old _ (current ..),
        fun z no => (rule_next ..).mpr (.inl (prev.cold z no))⟩

/-- Retain exactly the real edges induced by the surviving vertices. -/
def surviving (fs : List (Frame V)) (xs : List V) : Pairs V :=
  (links fs).filter fun e => decide (e.1 ∈ xs ∧ e.2 ∈ xs)

def crossing (q : State V) (es : Pairs V) :=
  es.filter fun e => decide (q.rep e.1 ≠ q.rep e.2)

open Classical
noncomputable section

def groupRoots (q : State V) (F : Region V) (live : Bool) : List V :=
  q.roots.filter fun r => decide (hits F (q.cell r) ∧ (q.active r ↔ live = true))

def groups (q : State V) (F : Region V) (live : Bool) :=
  (groupRoots q F live).map q.cell

variable {q : State V} {F : Region V} {f : Frame V}

theorem in_groups {b : Bool} :
    D ∈ groups q F b ↔ ∃ r ∈ q.roots, hits F (q.cell r) ∧
      (q.active r ↔ b = true) ∧ D = q.cell r := by
  simp only [groups,groupRoots,List.mem_map,List.mem_filter,decide_eq_true_eq]
  grind

theorem in_partition :
    D ∈ groups q F true ++ groups q F false ↔ ∃ r ∈ q.roots, hits F (q.cell r) ∧ D = q.cell r := by
  rw [List.mem_append,in_groups,in_groups]
  constructor
  · rintro (⟨r,m,f,_,e⟩ | ⟨r,m,f,_,e⟩) <;> exact ⟨_,m,f,e⟩
  rintro ⟨r,m,f,e⟩
  by_cases live : q.active r
  · exact .inl ⟨_,m,f,by simp [live],e⟩
  exact .inr ⟨_,m,f,by simp [live],e⟩

theorem covers (a : Sound I A q) (fx : F x) :
    q.cell x ∈ groups q F true ++ groups q F false := by
  apply in_partition.mpr
  have eq : q.cell x = q.cell (q.rep x) := by funext u; simp only [State.cell,a.root _ (a.listed x)]
  exact ⟨_,a.listed x,⟨x,fx,Eq.symm (a.root _ (a.listed x))⟩,eq⟩

omit [DecidableEq V] in
theorem cells_distinct (a : Sound I A q) {rs : List V} (d : rs.Nodup)
    (sub : ∀ r ∈ rs, r ∈ q.roots) : (rs.map q.cell).Nodup := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp d
    obtain ⟨m,rest⟩ := List.forall_mem_cons.mp sub
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail rest⟩
    intro mr
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp mr
    have e : q.rep r = q.rep z := show q.cell z r from eq.symm ▸ (show q.cell r r from rfl)
    rw [a.root _ m,a.root _ (rest _ mz)] at e
    exact absent (e.symm ▸ mz)

theorem partition_nodup (a : Sound I A q) :
    (groups q F true ++ groups q F false).Nodup := by
  unfold groups
  rw [← List.map_append]
  apply cells_distinct a
  · rw [List.nodup_append]
    refine ⟨a.nodup.sublist List.filter_sublist,a.nodup.sublist List.filter_sublist,?_⟩
    simp [groupRoots]
    grind
  · intro r m
    rcases List.mem_append.mp m with ml | mr <;> exact (List.mem_filter.mp ‹_›).1

theorem partition_apart (q : State V) (F : Region V) :
    Apart (groups q F true ++ groups q F false) := by
  intro B D mb md ne v bv dv
  obtain ⟨r,_,_,rfl⟩ := in_partition.mp mb
  obtain ⟨z,_,_,rfl⟩ := in_partition.mp md
  have eq : q.rep r = q.rep z := Eq.trans (Eq.symm bv) dv
  exact ne (by funext u; simp only [State.cell,eq])

end

end Orienteering.Growth
