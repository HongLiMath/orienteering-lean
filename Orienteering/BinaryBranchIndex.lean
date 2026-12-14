import Orienteering.BinaryBranchKeys

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}


theorem index_bound (h : i ≤ j) (d : b ≤ 2) (l : 3*(j+1) ≤ t₀) :
    Program.Parallel.index b j t₀ i ≤ t₀ := by
  simp only [Program.Parallel.index]
  split
  · exact Nat.zero_le _
  split <;> omega

omit [DecidableEq V] in
theorem Endpoints.combine (h : Endpoints net) (g : Endpoints other) :
    Endpoints (Program.Parallel.combine net other) := by
  intro e m
  rcases List.mem_append.mp m with l|l
  · obtain ⟨a,u,rfl⟩ := List.mem_map.mp l
    have d : 3*(net.sink+1) ≤ Program.Parallel.finish net other := by
      unfold Program.Parallel.finish; omega
    exact ⟨index_bound (h a u).1 (by decide : 1 ≤ 2) d,
      index_bound (h a u).2 (by decide : 1 ≤ 2) d⟩
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp l
  have d : 3*(other.sink+1) ≤ Program.Parallel.finish net other := by
    unfold Program.Parallel.finish; omega
  exact ⟨index_bound (g a u).1 (Nat.le_refl 2) d,index_bound (g a u).2 (Nat.le_refl 2) d⟩

def rename (d last sink : Nat) (f : Label V) : Eval (Label V) :=
  let a := Program.Parallel.index d last sink
  ⟨{f with src := a f.src, dst := a f.dst},32*(last+sink+f.src+f.dst+1)⟩

def renameCost (n m : Nat) := 32*(n+m+n+n+1)

omit [DecidableEq V] in
theorem NetworkCopy.rename_arcs (h : NetworkCopy k Z net) (v : Endpoints net)
    (a : FitsSize net n) (d : Nat) (l : i ≤ m) :
    Paired (Labelled k) (visit (rename d Z.sink i) Z.arcs).out
      (net.arcs.map (arc (Program.Parallel.index d net.sink i))) ∧
    (visit (rename d Z.sink i) Z.arcs).work ≤ visitCost n (renameCost n m) := by
  rw [h.sink]
  refine ⟨visit_pair h.arcs ?_,visit_work ?_ (Nat.le_trans (Nat.le_of_eq h.arcs.length) a.arcs)⟩
  · intro x y r
    simp only [rename,arc,r.src,r.dst]
    exact ⟨rfl,rfl,r.emit,r.credit,r.fee⟩
  intro x hx
  have exists_arc : ∃ y ∈ net.arcs, Labelled k x y := by
    have aux {es : List (DP.Arc V)} {xs : List (Label V)} (f : Paired (Labelled k) xs es)
        (u : x ∈ xs) : ∃ y ∈ es, Labelled k x y := by
      induction f with
      | nil => exact False.elim (List.not_mem_nil u)
      | cons g _ ih =>
        rcases List.mem_cons.mp u with rfl|t
        · exact ⟨_,List.mem_cons_self,g⟩
        obtain ⟨q,u,z⟩ := ih t
        exact ⟨q,List.mem_cons_of_mem _ u,z⟩
    exact aux h.arcs hx
  obtain ⟨y,u,r⟩ := exists_arc
  obtain ⟨p,q⟩ := v _ u
  have e := a.sink
  simp only [rename,r.src,r.dst,renameCost]
  omega

end Orienteering.Binary
