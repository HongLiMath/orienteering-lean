import Orienteering.StripRecords

/-! A finite reference implementation of the strip subproblem. The
compression and network have polynomial size. Generating the initial
list of words in this implementation is exponential. -/
namespace Orienteering.Strip
open DP Grid Program
variable {V : Type} (I : Instance V) [DecidableEq V]

def available (a : V) (i j : State V) :=
  I.vertices.filter (region I a i j)

theorem mem_available (a : V) (i j : State V) (v : V) :
    v ∈ available I a i j ↔ v ∉ past I a i ∧ v ∈ past I a j := by
  simp [available,region,I.complete]

def exhaustive : Pool V := fun a _ _ i j =>
  words (available I a i j) I.vertices.length

theorem best_mem (x y : V) (B : Rat) (ps : List (List V)) :
    best I x y B ps ∈ []::ps := by
  induction ps with
  | nil => exact .head _
  | cons p ps ih =>
    rw [best]
    split
    · exact .tail _ (.head _)
    · rcases List.mem_cons.mp ih with e | m
      · rw [e]; exact .head _
      · exact .tail _ (.tail _ m)

omit [DecidableEq V] in
theorem word_subset (A : List V) (n : Nat) {p : List V} (m : p ∈ words A n) : p ⊆ A := by
  induction n generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    exact List.nil_subset _
  | succ n ih =>
    rw [words,List.mem_cons,List.mem_flatMap] at m
    rcases m with rfl | ⟨x,xm,t⟩
    · exact List.nil_subset _
    obtain ⟨xs,xsm,rfl⟩ := List.mem_map.mp t
    intro z h
    rcases List.mem_cons.mp h with rfl | h
    · exact xm
    · exact ih xsm h

theorem restricted_word (A : List V) {p : List V} (sub : p ⊆ A) (nd : p.Nodup) :
    p ∈ words A I.vertices.length := by
  have embed : ∀ n, p.length ≤ n → p ∈ words A n := by
    intro n
    induction n generalizing p with
    | zero =>
      intro h
      have e : p = [] := by simpa using h
      rw [e]; exact .head _
    | succ n ih =>
      cases p with
      | nil => intro _; exact .head _
      | cons x xs =>
        intro le
        have st : xs ⊆ A := fun _ m => sub (.tail _ m)
        have rest := ih st (List.nodup_cons.mp nd).2 (by simpa using le)
        exact .tail _ (List.mem_flatMap.mpr ⟨x,sub (.head _),
          List.mem_map.mpr ⟨xs,rest,rfl⟩⟩)
  exact embed _ (nodup_bound _ _ nd (fun _ _ => I.complete _))

/-- One representative per budget. The initial generator is kept
separate so its running time cannot be hidden in the output bound. -/
def compress (source : Pool V) : Pool V := fun a b R i j =>
  let x := loc a b i
  let y := loc a b j
  let ps := source a b R i j
  (List.range (cap (size I)+1)).map fun k : Nat =>
    tidy x y (best I x y ((k : Rat)*unit I R) ps)

theorem compress_size (P : Pool V) :
    PoolSize (compress I P) (cap (size I)+1) I.vertices.length := by
  intro a b R i j
  constructor
  · simp [compress]
  · intro p m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact nodup_bound _ _ (tidy_proper _ _ _).1 (fun _ _ => I.complete _)

theorem represent_budget {a x y : V} {i j : State V} {vs o : List V} {B : Rat}
    (ends : Ends x y vs) (inside : Inside I a i j vs)
    (same : ∀ z, z ∈ route x y o ↔ z ∈ vs) (nd : o.Nodup) (feas : length I x y o ≤ B) :
    let p := tidy x y (best I x y B (words (available I a i j) I.vertices.length))
    Inside I a i j (route x y p) ∧ value I vs ≤ reward I x y p ∧ length I x y p ≤ B := by
  let A := available I a i j
  let ps := words A I.vertices.length
  let p := best I x y B ps
  have sub : o ⊆ A := by
    intro z m
    exact (mem_available I a i j z).mpr
      (inside z ((same z).mp (.tail _ (List.mem_append.mpr (.inl m)))))
  have listed : o ∈ ps := restricted_word I _ sub nd
  obtain ⟨le,dominates⟩ := best_spec I x y B (Rat.le_trans (direct_le I _ _ _) feas) ps
  have locs : p ⊆ A := by
    rcases List.mem_cons.mp (best_mem I x y B ps) with h | h
    · change best I x y B ps ⊆ A
      rw [h]; exact List.nil_subset _
    · exact word_subset A _ h
  refine ⟨?_,?_,Rat.le_trans (shortcut_length I x y (tidy_sublist x y p)) le⟩
  · intro z m
    change z ∈ route x y (tidy x y p) at m
    rw [route,List.mem_cons,List.mem_append,List.mem_singleton] at m
    rcases m with rfl | m | rfl
    · exact inside _ (endpoints ends).1
    · exact (mem_available I a i j z).mp (locs ((mem_tidy x y z p).mp m).1)
    · exact inside _ (endpoints ends).2
  · rw [← same_visits I same]
    exact Rat.le_trans (dominates o (.tail _ listed) feas) (tidy_reward I x y p)

theorem exhaustive_serves : Serves I (compress I (exhaustive I)) := by
  intro a b R pos i j vs ends nd limited small _ inside
  obtain ⟨o,same,dist,simple⟩ := represent I ends nd
  obtain ⟨k,km,low,high⟩ := budget_index I pos nd limited small
  have feas := Rat.le_trans (show length I _ _ o ≤ along I.d vs by rw [dist]; exact Rat.le_refl) low
  obtain ⟨locality,gain,cost⟩ := represent_budget I ends inside same simple feas
  obtain ⟨w,save,plan,h⟩ := comparison_flow I a R (by grind) ends
  refine ⟨_,List.mem_map.mpr ⟨k,km,rfl⟩,locality,gain,w,save,plan,?_⟩
  unfold exhaustive
  grind

end Orienteering.Strip
