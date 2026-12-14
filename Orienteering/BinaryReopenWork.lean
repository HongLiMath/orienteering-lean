import Orienteering.BinaryReopen

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}
variable {cfg cfg' : Config V E} {post : Discount.State V E}
open Growth.Param
variable {tree : Wood V} {x₁ y₁ : V} {ps qs arcs links : List (V × V)}

def reopenCost (k n m t : Nat) := t*(inspectCost k m+followCost k n)+1

theorem reopen_bounds (u : Data k T I B) (_a : links.length ≤ n)
    (l : arcs.length+ts.length*k ≤ m) :
    let y := reopen T k n links arcs ts
    y.out.length ≤ m ∧ y.work ≤ reopenCost k n m ts.length := by
  induction ts generalizing arcs with
  | nil => simpa [reopen,reopenCost] using l
  | cons z ts ih =>
    rw [List.length_cons,Nat.succ_mul] at l
    have e : arcs.length ≤ m := by omega
    have w : inspectCost k arcs.length ≤ inspectCost k m :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _
    simp only [reopen,reopenCost,List.length_cons,Nat.succ_mul ts.length]
    split
    · rename_i x y _ _
      have r := follow_len T links x y T.vertices.length
      have d : T.vertices.length ≤ k := by rw [u.vertices]; exact u.size
      obtain ⟨p,q⟩ := ih (arcs:=arcs++follow T links x y T.vertices.length)
        (by rw [List.length_append];omega)
      unfold reopenCost at q
      exact ⟨p,by simp only; omega⟩
    · exact ⟨e,by simp only; omega⟩

def resultCost (k n c : Nat) :=
  selectedCost k n c+reopenCost k n (n+n*k) n+6

def result (T : Tables V) (k n c : Nat) (links : List (V × V)) (edges : E → V × V)
    (cfg : Config V E) :=
  let u := selected k n c edges cfg
  let z := reopen T k n links u.out cfg.top
  (⟨z.out,u.work+z.work+6⟩ : Eval _)

theorem Aligned.result_spec (a : Aligned k n b cfg state) (v : Weights n c state)
    (u : Data k T I B) (l : tree.links.length ≤ n) (h : state.top.length ≤ n)
    (edges : E → V × V) :
    let y := result T k n c tree.links edges cfg
    y.out = Discount.reopen I tree (Discount.selected edges state.es state.w) state.top ∧
    y.work ≤ resultCost k n c ∧ y.out.length ≤ n+n*k := by
  obtain ⟨e,t,d⟩ := a.selected_spec v edges
  have ct : cfg.top.length ≤ n := Nat.le_trans (Nat.le_of_eq a.top.length) h
  obtain ⟨p,q⟩ := reopen_bounds (ts:=cfg.top) u l (Nat.add_le_add d (Nat.mul_le_mul_right k ct))
  have z : (reopen T k n tree.links (selected k n c edges cfg).out cfg.top).work ≤
      reopenCost k n (n+n*k) n :=
    Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_right _ ct) _)
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add t z) _,p⟩
  simp only [result,e,reopen_eq u a.top]
end Rounding

end Flow

end Orienteering.Binary
