import Orienteering.IncidentCheck

/-! The screening computation has no visited-subset states. Use it
whenever it certifies the entire strip and open the prefix table only
on failure. The proof of the ratio makes no assumption on success. -/
namespace Orienteering.Adaptive
open Grid Strip Program
variable {V : Type} (I : Instance V) [DecidableEq V]

def light : Pool V := fun a b R i j =>
  let x := loc a b i
  let y := loc a b j
  let A := available I a i j
  if x ∈ A ∧ y ∈ A then Incident.routes I x y R A else []

def ready (a b : V) (R : Rat) (i j : State V) :=
  let x := loc a b i
  let y := loc a b j
  let A := available I a i j
  if x ∈ A ∧ y ∈ A then Incident.check I a x y R A else true

def pool : Pool V := fun a b R i j =>
  if ready I a b R i j then light I a b R i j else Prefix.pool I a b R i j

theorem serves : Serves I (pool I) := by
  intro a b R pos i j vs e nd lim sm sub inside
  have avail : vs ⊆ available I a i j :=
    fun v m => (mem_available I a i j v).mpr (inside v m)
  have both := And.intro (avail (endpoints e).1) (avail (endpoints e).2)
  by_cases h : ready I a b R i j = true
  · simp only [pool,h,if_true,light,if_pos both]
    simp only [ready,if_pos both] at h
    have simple : (available I a i j).Nodup := List.filter_sublist.nodup I.once
    obtain ⟨p,m,inA,le,rest⟩ := Incident.sound I h (by grind) simple e nd avail
    refine ⟨p,m,?_,le,rest⟩
    intro z hz
    rw [route,List.mem_cons,List.mem_append,List.mem_singleton] at hz
    rcases hz with rfl | m | rfl
    · exact inside _ (endpoints e).1
    · exact (mem_available I a i j _).mp (inA m)
    · exact inside _ (endpoints e).2
  · simp only [pool,if_neg h]
    exact Prefix.serves I a b R pos i j vs e nd lim sm sub inside

def poolBound (N : Nat) := Incident.budgetCount N + (Prefix.width (N+1)+1)

theorem pool_size : PoolSize (pool I) (poolBound I.vertices.length) I.vertices.length := by
  intro a b R i j
  by_cases ok : ready I a b R i j = true
  · simp only [pool,if_pos ok,light]
    split
    · constructor
      · rw [Incident.routes,List.length_map]
        exact Nat.le_trans (Incident.size_bound I _ _ _ (List.length_filter_le _ _))
          (Nat.le_add_right _ _)
      · intro p mem
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
        exact nodup_bound _ _ (tidy_proper _ _ _).1 (fun _ _ => I.complete _)
    · simp
  · simp only [pool,if_neg ok]
    obtain ⟨c,l⟩ := Prefix.pool_size I a b R i j
    exact ⟨Nat.le_trans c (Nat.le_add_left _ _),l⟩

def D : Builder V := network I (pool I)

theorem records : Program.Records I (D I) (size I) :=
  Strip.records (serves I)

def output (s t : V) (B : Rat) := Program.solve I (D I) (size I) s t B

/-- All nonempty feasible instances with prescribed endpoints,
including coincident endpoints. No oracle or records argument. -/
theorem performance (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (s t : V) (B : Rat) (feasible : I.d s t ≤ B) :
    length I s t (output I s t B) ≤ B ∧ optimum I s t B ≤ 2 * reward I s t (output I s t B) :=
  Program.main_of_records I (D I) (size I) metric (Nat.le_refl _) (records I) s t B feasible

theorem lists (metric : ∀ x y, x ≠ y → 0 < I.d x y) :
    Covers I (walks (family I (D I) (size I))) :=
  quota_of_records I (D I) (size I) metric (Nat.le_refl _) (records I)

def m (N : Nat) := networkBound N (poolBound N) N
theorem size_bound : NetworkSize I (D I) (m I.vertices.length) :=
  network_size I _ (pool_size I)

theorem scans {a b : V} (ne : a ≠ b) :
    Program.scans (family I (D I) (size I) a b) ≤
      graphCount I.vertices.length * scanBound (size I) (m I.vertices.length) :=
  query_scans I _ (Nat.le_refl _) (size_bound I) ne

end Orienteering.Adaptive
