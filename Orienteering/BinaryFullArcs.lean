import Orienteering.BinaryIterateFlow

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

def full (k n c : Nat) (xs : Values E) (e : E) :=
  let v := fetch k n xs e
  let t := equal (c+1) v.out (input 0 1)
  (⟨t.out,v.work+t.work+4⟩ : Eval _)

def fullCost (k n c : Nat) := fetchCost k n+cost (c+1)+4

theorem full_spec (d : Fits k n c xs es weight) (m : e ∈ es) :
    (full k n c xs e).out = decide (weight e = 1) ∧
    (full k n c xs e).work ≤ fullCost k n c := by
  have h := (d.atKey e m).eq ((Holds.of_input (Size.one 0)).mono (Nat.zero_le c))
  simp only [full,fullCost]
  exact ⟨Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact h),
    Nat.add_le_add_right (Nat.add_le_add (fetch_work k d.short e) (Rel.work .eq _ _ (input 0 1))) _⟩

def selected (k n c : Nat) (edges : E → V × V) (cfg : Config V E) :=
  let z := select (full k n c cfg.values) cfg.arcs
  (⟨z.out.map edges,z.work+4*(n+1)⟩ : Eval _)

def selectedCost (k n c : Nat) := selectCost n (fullCost k n c)+4*(n+1)

omit [DecidableEq V] in
theorem Aligned.selected_spec (a : Aligned k n b cfg state) (v : Weights n c state)
    (edges : E → V × V) :
    let y := selected k n c edges cfg
    y.out = Discount.selected edges state.es state.w ∧
    y.work ≤ selectedCost k n c ∧ y.out.length ≤ n := by
  obtain ⟨e,t⟩ := select_spec (test:=full k n c cfg.values) (P:=fun e=>decide (state.w e = 1))
    v.size (fun _ m=>full_spec (a.values v) m)
  simp only [selected,a.arcs,Discount.selected,e,selectedCost,List.length_map]
  exact ⟨trivial,Nat.add_le_add_right t _,Nat.le_trans (List.length_filter_le ..) v.size⟩
end Rounding

end Flow

end Orienteering.Binary
