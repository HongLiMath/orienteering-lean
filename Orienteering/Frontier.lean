import Orienteering.Memory

/-! Keep one best representative for each key that actually occurs.
The code never enumerates sets of vertices to construct the keys. -/
namespace Orienteering.Frontier
variable {A K : Type} [DecidableEq K] (key : A → K) (score : A → Rat)

def insert (p : A) : List A → List A
  | [] => [p]
  | q::qs => if key p = key q then
      (if score q ≤ score p then p else q)::qs
    else q::insert p qs

def trim : List A → List A
  | [] => []
  | p::ps => insert key score p (trim ps)

theorem insert_mem {p q : A} {ps : List A} (m : q ∈ insert key score p ps) : q ∈ p::ps := by
  induction ps with
  | nil => exact m
  | cons x xs ih =>
    rw [insert] at m
    split at m
    · split at m <;> simp only [List.mem_cons] at m ⊢ <;> grind
    · rcases List.mem_cons.mp m with rfl | t
      · exact .tail _ (.head _)
      · rcases List.mem_cons.mp (ih t) with rfl | v
        · exact .head _
        · exact .tail _ (.tail _ v)

theorem trim_mem {p : A} {ps : List A} (m : p ∈ trim key score ps) : p ∈ ps := by
  induction ps with
  | nil => exact m
  | cons v vs ih =>
    rcases List.mem_cons.mp (insert_mem key score m) with rfl | h
    · exact .head _
    · exact .tail _ (ih h)

theorem insert_key {ps : List A} (p : A) (nd : (ps.map key).Nodup) :
    ((insert key score p ps).map key).Nodup := by
  induction ps with
  | nil => simp [insert]
  | cons q qs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    rw [insert]
    split
    · next eq =>
      split
      · rw [List.map_cons,eq]; exact nd
      · exact nd
    · next ne =>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      intro h
      obtain ⟨v,mem,same⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp (insert_mem key score mem) with rfl | m
      · exact ne same
      · exact notin (List.mem_map.mpr ⟨_,m,same⟩)

theorem distinct (ps : List A) : ((trim key score ps).map key).Nodup := by
  induction ps with
  | nil => simp [trim]
  | cons p ps ih => exact insert_key key score p ih

theorem insert_best {p x : A} {ps : List A} (h : x ∈ p::ps) :
    ∃ y ∈ insert key score p ps, key y = key x ∧ score x ≤ score y := by
  induction ps with
  | nil => exact ⟨x,h,rfl,Rat.le_refl⟩
  | cons q qs ih =>
    rw [insert]
    split
    · next eq =>
      rcases List.mem_cons.mp h with rfl | t
      · split
        · exact ⟨_,.head _,rfl,Rat.le_refl⟩
        · exact ⟨_,.head _,eq.symm,by grind⟩
      rcases List.mem_cons.mp t with rfl | m
      · split
        · exact ⟨_,.head _,eq,by assumption⟩
        · exact ⟨_,.head _,rfl,Rat.le_refl⟩
      exact ⟨_,.tail _ m,rfl,Rat.le_refl⟩
    · by_cases xq : x = q
      · subst x
        exact ⟨_,.head _,rfl,Rat.le_refl⟩
      obtain ⟨y,m,e,l⟩ := ih (by simp only [List.mem_cons] at h ⊢; grind)
      exact ⟨y,.tail _ m,e,l⟩

theorem best {p : A} {ps : List A} (m : p ∈ ps) :
    ∃ q ∈ trim key score ps, key q = key p ∧ score p ≤ score q := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact insert_best key score (.head _)
    · obtain ⟨q,m,e,v⟩ := ih m
      obtain ⟨z,h,f,w⟩ := insert_best key score (p := x) (.tail _ m)
      exact ⟨z,h,f.trans e,Rat.le_trans v w⟩

theorem width (ps : List A) (ks : List K) (occurs : ∀ p ∈ ps, key p ∈ ks) :
    (trim key score ps).length ≤ ks.length := by
  have sub : (trim key score ps).map key ⊆ ks := by
    intro k m
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp m
    exact occurs _ (trim_mem key score pm)
  simpa using nodup_bound _ _ (distinct key score ps) sub

end Orienteering.Frontier
