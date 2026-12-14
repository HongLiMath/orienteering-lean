import Orienteering.ByRecords
import Orienteering.Work

/-! Resource bounds after the unrounded networks have been produced.
The parameter m bounds the number of states, number of raw arcs and
size of a single arc payload. No assumption about records is needed. -/
namespace Orienteering.Program
open DP
variable {V : Type} (I : Instance V) (D : Builder V)

def NetworkSize (m : Nat) : Prop :=
  ∀ a b, a ≠ b → ∀ R ∈ Grid.radii I, (D a b R).sink ≤ m ∧ (D a b R).arcs.length ≤ m ∧
    ∀ e ∈ (D a b R).arcs, e.emit.length ≤ m

def passBound (n m : Nat) := n * ((n+1)*(n+1)) + 2*n*m
def cellBound (n m : Nat) := (n+m+1)*(columns n+1)
def scanBound (n m : Nat) :=
  let K := cellBound n m
  passBound n m * (K + K*(K+K)) + (columns n+1)*K

theorem path_payload {es : List (Arc V)} {m : Nat} (le : ∀ e ∈ es, e.emit.length ≤ m) :
    payload es ≤ es.length*m := by
  induction es with
  | nil => simp [payload]
  | cons e es ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp le
    rw [payload,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih r) l

variable [DecidableEq V] {n m : Nat} {a b : V} {g : Graph V}

theorem dimensions (hn : Grid.size I ≤ n) (sz : NetworkSize I D m) (ne : a ≠ b)
    (hg : g ∈ family I D n a b) :
    g.sink ≤ n+m ∧ g.edges.length ≤ passBound n m ∧
      ∀ e ∈ g.edges, e.emit.length ≤ m+1 := by
  rcases List.mem_append.mp hg with inc | back
  · obtain ⟨h,_,rfl⟩ := List.mem_map.mp inc
    refine ⟨Nat.le_trans hn (Nat.le_add_right _ _),?_,?_⟩
    · have plus := Nat.add_le_add_right hn 1
      exact Nat.le_trans (Grid.schedule_size I a b h)
        (Nat.le_trans (Nat.mul_le_mul hn (Nat.mul_le_mul plus plus)) (Nat.le_add_right _ _))
    · intro e he
      obtain ⟨_,_,_,_,_,_,rfl⟩ := (Grid.arc_mem I).mp (Grid.mem_pass he)
      exact Nat.succ_pos m
  · obtain ⟨R,hr,guess⟩ := List.mem_flatMap.mp back
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp guess
    obtain ⟨s,c,w⟩ := sz a b ne R hr
    refine ⟨Nat.le_trans s (Nat.le_add_left _ _),?_,?_⟩
    · exact Nat.le_trans (schedule_size _ _ _)
        (Nat.le_trans (Nat.mul_le_mul_left _ c) (Nat.le_add_left _ _))
    · intro e he
      obtain ⟨f,fm,_,rfl⟩ := pass_mem.mp (Grid.mem_pass he)
      exact Nat.le_succ_of_le (w f fm)

theorem after_build (hn : Grid.size I ≤ n) (sz : NetworkSize I D m) (ne : a ≠ b)
    (hg : g ∈ family I D n a b) :
    cells g ≤ cellBound n m ∧ allScans g ≤ scanBound n m ∧
      ∀ es p, es.Sublist g.edges → p ∈ table g es → p.path.length ≤ passBound n m * (m+1) := by
  obtain ⟨sink,edges,arc⟩ := dimensions I D hn sz ne hg
  have col := Nat.add_le_add_right ((sizes I D n hn a b ne).2 g hg) 1
  have K : cells g ≤ cellBound n m := Nat.mul_le_mul (Nat.add_le_add_right sink _) col
  refine ⟨K,?_,?_⟩
  · exact Nat.le_trans (allScans_le g)
      (Nat.add_le_add (Nat.mul_le_mul edges (Nat.add_le_add K
        (Nat.mul_le_mul K (Nat.add_le_add K K)))) (Nat.mul_le_mul col K))
  · intro es p sub mem
    exact Nat.le_trans (stored_path_size _ _ _ mem)
      (Nat.le_trans (path_payload (fun e he => arc e (sub.subset he)))
        (Nat.mul_le_mul_right _ (Nat.le_trans sub.length_le edges)))

def scans (gs : List (Graph V)) := (gs.map allScans).sum

theorem query_scans (hn : Grid.size I ≤ n) (sz : NetworkSize I D m) (ne : a ≠ b) :
    scans (family I D n a b) ≤ graphCount I.vertices.length * scanBound n m := by
  have sum : ∀ gs : List (Graph V), (∀ g ∈ gs, allScans g ≤ scanBound n m) →
      scans gs ≤ gs.length * scanBound n m := by
    intro gs
    induction gs with
    | nil => simp [scans]
    | cons g gs ih =>
      intro each
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp each
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add h (ih rest)
  exact Nat.le_trans (sum _ (fun _ hg => (after_build I D hn sz ne hg).2.1))
    (Nat.mul_le_mul_right _ ((sizes I D n hn a b ne).1))

end Orienteering.Program
