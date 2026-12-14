import Orienteering.PackedPrepare

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

open Program Poly Growth.Param

def perGraphRead (N m : Nat) :=
  5+passBound (N+1) m*5+passBound (N+1) m*(m+1)*(N+6)

theorem read_le (I : Instance V) (D : Builder V)
    (sz : NetworkSize I D m) (ne : a ≠ b) :
    (readGraphs a b (family I D (Grid.size I) a b)).work ≤
      1+graphCount I.vertices.length*perGraphRead I.vertices.length m := by
  have sub (gs : List (Graph V)) (mem : gs ⊆ family I D (Grid.size I) a b) :
      (readGraphs a b gs).work ≤ 1+gs.length*perGraphRead I.vertices.length m := by
    induction gs with
    | nil => simp [readGraphs]
    | cons g gs ih =>
      obtain ⟨_,edges,l⟩ := dimensions I D (Nat.le_refl _) sz ne (mem (.head _))
      have le := Nat.le_trans (readArcs_le I a b g.edges)
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ edges) _)
          (Nat.mul_le_mul_right _ (Nat.le_trans (path_payload l) (Nat.mul_le_mul_right _ edges))))
      specialize ih (fun {_} h => mem (.tail _ h))
      simp only [readGraphs,List.length_cons,Nat.succ_mul,perGraphRead,Grid.size] at le ih ⊢
      omega
  exact Nat.le_trans (sub _ (fun {_} h => h))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (sizes I D _ (Nat.le_refl _) a b ne).1) _)

def opening (N m : Nat) := N*2*(1+graphCount N*perGraphRead N m)

theorem opening_poly {f : Nat → Nat} (h : Poly f) : Poly (fun n => opening n (f n)) := by
  have p : Poly (fun n => passBound (n+1) (f n)) := by
    have l := succ.plus (constant 1)
    exact (succ.times (l.times l)).plus (((constant 2).times succ).times h)
  have label := ((constant 5).plus (p.times (constant 5))).plus
    ((p.times (h.plus (constant 1))).times (input.plus (constant 6)))
  exact (input.times (constant 2)).times ((constant 1).plus (graphs.times label))

def readWork (I : Instance V) (D : Builder V) (a b : V) :=
  visits (fun z : V × V =>
    (readGraphs z.1 z.2 (family I D (Grid.size I) z.1 z.2)).work) (queries I a b)

theorem readWork_le (I : Instance V) (D : Builder V) (a b : V)
    (size : NetworkSize I D m) :
    readWork I D a b ≤ opening I.vertices.length m := by
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I a b))
  intro z mem
  apply read_le I D size
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp mem
  obtain ⟨vx,vy⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact vx.symm
  exact vy

end Orienteering.DP.Packed
