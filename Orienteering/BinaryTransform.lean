import Orienteering.BinarySolveBoard

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} {e : DP.Arc V} {es : List (DP.Arc V)}
  {net : Program.Network V} {A : List (Arc V)} {g : DP.Graph V}
variable {w : Label V} {ws : List (Label V)}

variable {Z : Net V} {H K : Nat} {prices : List Rat} {inputs : List Fraction}


theorem visit_spec {X Y U W : Type} {P : X → Y → Prop} {Q : U → W → Prop}
    {xs : List X} {ys : List Y} {f : X → Eval U} {g : Y → W}
    (a : Paired P xs ys) (h : ∀ x y, P x y → Q (f x).out (g y) ∧ (f x).work ≤ m)
    (l : ys.length ≤ n) :
    Paired Q (visit f xs).out (ys.map g) ∧ (visit f xs).work ≤ visitCost n m := by
  refine ⟨visit_pair a (fun x y t => (h x y t).1),visit_work ?_ (a.length ▸ l)⟩
  clear l
  induction a with
  | nil => exact fun _ u => False.elim (List.not_mem_nil u)
  | cons d _ ih =>
    intro x u
    rcases List.mem_cons.mp u with rfl|v
    · exact (h _ _ d).2
    · exact ih _ v

def readLabel (k : Nat) (e : DP.Arc V) : Eval (Label V) :=
  ⟨⟨e.src,e.dst,e.emit,input k e.credit,input k e.cost⟩,32*(k+1)⟩

def readNet (k : Nat) (net : Program.Network V) :=
  let t := visit (readLabel k) net.arcs
  (⟨Net.mk net.sink t.out,t.work+4⟩ : Eval _)

def netCost (k m : Nat) := visitCost m (32*(k+1))+4

theorem read_net (h : ArcBounds k net) (l : net.arcs.length ≤ m) :
    NetworkCopy k (readNet k net).out net ∧ (readNet k net).work ≤ netCost k m := by
  have g (e : DP.Arc V) (mem : e ∈ net.arcs) :
      Labelled k (readLabel k e).out e := by
    have a := h e mem
    exact ⟨rfl,rfl,rfl,Holds.of_input a.1,Holds.of_input a.2⟩
  have p := visit_same (Q := Labelled k) (f := readLabel k) (g := id) g
  rw [List.map_id] at p
  exact ⟨⟨rfl,p⟩,Nat.add_le_add_right (visit_work (f := readLabel k) (m := 32*(k+1)) (fun _ _ => Nat.le_refl _) l) _⟩

theorem compile_scales (h : NetworkCopy k Z net) (d : Paired (Holds b) inputs prices)
    (w : Program.columns n + tickBits n b ≤ k) (l : net.arcs.length ≤ m)
    (len : prices.length ≤ H) :
    let y := visit (fun p => compile k n p Z) inputs
    Paired (Copy k) y.out (prices.map (Program.compile net n)) ∧
    y.work ≤ visitCost H (compileCost k n m) :=
  visit_spec d (fun _ _ u => ⟨compile_correct h u w,compile_work h u w l⟩) len

end Orienteering.Binary
