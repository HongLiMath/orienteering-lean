import Orienteering.BinaryFromLists

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}


structure Cell (V : Type) where
  rep : V
  fixed : Bool
  cash : Fraction
  age : Fraction

structure Snapshot (V : Type) where
  roots : List V
  live : List V
  cells : List (V × Cell V)

def seek (x : V) : List (V × Cell V) → Cell V
  | [] => ⟨x,false,zero,zero⟩
  | (v,c)::ls => if x = v then c else seek x ls

def Snapshot.atV (r : Snapshot V) (x : V) := seek x r.cells

def Snapshot.active (r : Snapshot V) (x : V) := (r.atV x).rep ∈ r.live
instance (r : Snapshot V) (x : V) : Decidable (r.active x) :=
  inferInstanceAs (Decidable ((r.atV x).rep ∈ r.live))

structure Describes (c : Cell V) (s : State V) (x : V) : Prop where
  rep : c.rep = s.rep x
  fixed : c.fixed = s.fixed x
  cash : Represents c.cash (s.cash x)
  age : Represents c.age (s.age x)

structure View (I : Instance V) (r : Snapshot V) (s : State V) : Prop where
  roots : r.roots = s.roots
  live : r.live = s.live
  size : r.cells.length = I.vertices.length
  cell : ∀ x, Describes (r.atV x) s x

structure Bound (w : Nat) (s : State V) : Prop where
  roots : s.roots.length ≤ w
  live : s.live.length ≤ w
  cash : ∀ x, Size w (s.cash x)
  age : ∀ x, Size w (s.age x)

variable {r : Snapshot V}

theorem View.active (a : View I r s) (x : V) : r.active x ↔ s.active x := by
  simp only [Snapshot.active,State.active,(a.cell x).rep,a.live]

theorem View.cash (a : View I r s) (b : Bound w s) (x : V) :
    Holds w (r.atV x).cash (s.cash x) := ⟨(a.cell x).cash,b.cash x⟩

theorem View.age (a : View I r s) (b : Bound w s) (x : V) :
    Holds w (r.atV x).age (s.age x) := ⟨(a.cell x).age,b.age x⟩

theorem seek_map (x : V) (f : V → Cell V) (m : x ∈ vs) :
    seek x (vs.map (fun y => (y,f y))) = f x := by
  induction vs with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons y ys ih =>
    rw [List.map_cons,seek]
    split
    next eq => subst y; rfl
    next ne => exact ih ((List.mem_cons.mp m).resolve_left ne)

def fill (vs roots live : List V) (f : V → Eval (Cell V)) :=
  let g := fun v => (⟨(v,(f v).out),(f v).work+2⟩ : Eval _)
  let a := visit g vs
  (⟨Snapshot.mk roots live a.out,a.work+4⟩ : Eval _)

theorem fill_view {f : V → Eval (Cell V)} (I : Instance V) (s : State V)
    (h : ∀ v, Describes (f v).out s v) :
    View I (fill I.vertices s.roots s.live f).out s := by
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [fill,visit_out,List.length_map]
  intro x
  simp only [Snapshot.atV,fill,visit_out,seek_map x _ (I.complete x)]
  exact h x

def fillCost (k m : Nat) := visitCost k (m+2)+4

omit [DecidableEq V] in
theorem fill_work {f : V → Eval (Cell V)} (roots live : List V)
    (l : vs.length ≤ k) (h : ∀ x, (f x).work ≤ m) :
    (fill vs roots live f).work ≤ fillCost k m := by
  let g := fun v => (⟨(v,(f v).out),(f v).work+2⟩ : Eval _)
  have u := visit_work (f := g) (fun v _ => Nat.add_le_add_right (h v) 2) l
  exact Nat.add_le_add_right u _

end Forest

end Orienteering.Binary
