import Orienteering.BinaryTable

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


structure Room (n : Nat) (g : DP.Graph V) : Prop where
  sink : g.sink ≤ n
  cap : g.cap ≤ n
  length : g.edges.length ≤ n
  emit : ∀ e ∈ g.edges, e.emit.length ≤ n

def slots (n : Nat) := (n+1)*(n+1)

theorem Room.cells (h : Room n g) : DP.cells g ≤ slots n :=
  Nat.mul_le_mul (Nat.succ_le_succ h.sink) (Nat.succ_le_succ h.cap)

theorem stored_key (t : p ∈ DP.table g es) : p.node ≤ g.sink ∧ p.units ≤ g.cap := by
  cases es with
  | nil =>
    obtain rfl := List.mem_singleton.mp t
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons e es =>
    obtain ⟨k,m,u⟩ := List.mem_filterMap.mp t
    have eq := (DP.choose_sound _ _ _ u).2
    obtain ⟨i,hi,l⟩ := List.mem_flatMap.mp m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp l
    have a : p.node = i := congrArg Prod.fst eq
    have b : p.units = j := congrArg Prod.snd eq
    rw [a,b]
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hi),Nat.le_of_lt_succ (List.mem_range.mp hj)⟩

def Small (n : Nat) (x : Row V) :=
  x.node ≤ n ∧ x.units ≤ n ∧ x.path.length ≤ n*n

theorem Paired.left (h : Paired (Matches k) rs ps) (m : x ∈ rs) :
    ∃ p ∈ ps, Matches k x p := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,a⟩
    obtain ⟨q,l,d⟩ := ih m
    exact ⟨q,List.mem_cons_of_mem _ l,d⟩

theorem Room.small (r : Room n g) (sub : es.Sublist g.edges)
    (h : Paired (Matches k) rs (DP.table g es)) :
    rs.length ≤ slots n ∧ ∀ x ∈ rs, Small n x := by
  refine ⟨Nat.le_trans (Nat.le_of_eq h.length) (Nat.le_trans (DP.table_size ..) r.cells),?_⟩
  intro x l
  obtain ⟨p,t,a⟩ := h.left l
  have w := stored_key t
  have len := DP.stored_path_size g es p t
  have d := Program.path_payload (es := es) (m := n) fun e m => r.emit e (sub.subset m)
  unfold Small
  rw [a.node,a.units,a.path]
  exact ⟨Nat.le_trans w.1 r.sink,Nat.le_trans w.2 r.cap,
    Nat.le_trans len (Nat.le_trans d (Nat.mul_le_mul_right _ (Nat.le_trans sub.length_le r.length)))⟩

end Orienteering.Binary
