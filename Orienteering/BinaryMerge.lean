import Orienteering.BinaryBranchIndex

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


structure Built (k n H : Nat) (d : Eval (Net V)) (net : Program.Network V) : Prop where
  copy : NetworkCopy k d.out net
  fit : FitsSize net n
  keys : Endpoints net
  time : d.work ≤ H

def merge (x y : Eval (Net V)) :=
  let i := x.out.sink
  let j := y.out.sink
  let target := 3*(i+j+1)
  let a := visit (rename 1 i target) x.out.arcs
  let b := visit (rename 2 j target) y.out.arcs
  (⟨Net.mk target (a.out++b.out),
    x.work+y.work+a.work+b.work+8*(a.out.length+1)+24*(i+j+1)⟩ : Eval _)

def mergeCost (n m H K : Nat) :=
  H+K+visitCost n (renameCost n (Evaluation.joint n m))+visitCost m (renameCost m (Evaluation.joint n m))+
    8*(n+1)+24*(n+m+1)

omit [DecidableEq V] in
theorem Built.merge_spec (h : Built k n H D₁ net) (g : Built k m K D₂ other) :
    Built k (Evaluation.joint n m) (mergeCost n m H K) (merge D₁ D₂)
      (Program.Parallel.combine net other) := by
  have e := Nat.succ_le_succ (Nat.add_le_add h.fit.sink g.fit.sink)
  have l : Program.Parallel.finish net other ≤ Evaluation.joint n m := Nat.mul_le_mul_left _ e
  obtain ⟨a,w⟩ := h.copy.rename_arcs h.keys h.fit 1 l
  obtain ⟨b,u⟩ := g.copy.rename_arcs g.keys g.fit 2 l
  have length := a.length
  rw [List.length_map] at length
  have v := Nat.mul_le_mul_left 8 (Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq length) h.fit.arcs))
  have cost := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h.time g.time) w) u) v
  simp only [h.copy.sink,g.copy.sink] at a b cost
  refine ⟨?_,h.fit.together g.fit,h.keys.combine g.keys,?_⟩
  · simp only [merge,h.copy.sink,g.copy.sink]
    exact ⟨rfl,a.append b⟩
  · simp only [merge,h.copy.sink,g.copy.sink]
    exact Nat.add_le_add cost (Nat.mul_le_mul_left 24 e)

omit [DecidableEq V] in
theorem Built.mono (h : Built k n H D₁ net) (l : k ≤ b) : Built b n H D₁ net :=
  ⟨h.copy.mono l,h.fit,h.keys,h.time⟩

theorem emit_le {N : Nat} (k : Nat) (l : n ≤ m) : emitBits N k n ≤ emitBits N k m :=
  Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left (k+1) l) _) _) _) _

end Orienteering.Binary
