import Orienteering.BinaryPass

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} {e : DP.Arc V} {es : List (DP.Arc V)}
  {net : Program.Network V} {A : List (Arc V)} {g : DP.Graph V}
variable {w : Label V} {ws : List (Label V)}


def copies (A : List (Arc V)) : Nat → Eval (List (Arc V))
  | 0 => ⟨[],1⟩
  | j+1 =>
    let r := copies A j
    ⟨r.out++A,r.work+4*r.out.length+6⟩

theorem copies_match (h : Paired (Edge k) A es) (n : Nat) :
    Paired (Edge k) (copies A n).out (Grid.passes es n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact ih.append h

def copyRate (n m : Nat) := 4*(n*m)+6

theorem copies_bound (a : A.length ≤ m) (h : i ≤ n) :
    (copies A i).out.length ≤ i*m ∧ (copies A i).work ≤ i*copyRate n m+1 := by
  induction i with
  | zero => simp [copies]
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le h)
    have p := Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.le_of_succ_le h))
    rw [copies,Nat.succ_mul i,Nat.succ_mul i]
    simp only [List.length_append]
    unfold copyRate at *
    omega

structure Net (V : Type) where
  sink : Nat
  arcs : List (Label V)

structure NetworkCopy (k : Nat) (z : Net V) (net : Program.Network V) : Prop where
  sink : z.sink = net.sink
  arcs : Paired (Labelled k) z.arcs net.arcs

def compile (k n : Nat) (x : Fraction) (z : Net V) :=
  let f := tick k n x
  let c := limit k n f.out
  let a := pass k n f.out c.out z.arcs
  let r := copies a.out (2*n)
  let d : Board V := ⟨z.sink,Program.columns n,zero,r.out⟩
  (⟨d,f.work+c.work+a.work+r.work+8*(Program.columns n+1)⟩ : Eval _)

variable {z : Net V}

theorem round_pass (a : NetworkCopy k z net) (h : Holds b p x)
    (l : Program.columns n+tickBits n b ≤ k) :
    let u := (tick k n p).out
    Paired (Edge k) (pass k n u (limit k n u).out z.arcs).out (Program.pass net n x) :=
  pass_copy a.arcs (tick_holds h (Nat.le_trans (Nat.le_add_left ..) l)) (limit_holds h l) l

theorem compile_correct (a : NetworkCopy k z net) (h : Holds b p x)
    (l : Program.columns n+tickBits n b ≤ k) :
    Copy k (compile k n p z).out (Program.compile net n x) := by
  have d := copies_match (round_pass a h l) (2*n)
  simp only [compile,Program.compile]
  exact ⟨a.sink,rfl,zero_rep,d⟩

def compileCost (k n m : Nat) :=
  tickCost k+scaleCost k+(m*passRate k n+1)+
    (2*n*copyRate (2*n) m+1)+8*(Program.columns n+1)

theorem compile_work (a : NetworkCopy k z net) (h : Holds b p x)
    (l : Program.columns n+tickBits n b ≤ k) (le : net.arcs.length ≤ m) :
    (compile k n p z).work ≤ compileCost k n m := by
  let u := (tick k n p).out
  have d := (round_pass a h l).length
  have c : (Program.pass net n x).length ≤ m := by
    rw [Program.pass,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) le
  have rep := (copies_bound (Nat.le_trans (Nat.le_of_eq d) c) (Nat.le_refl (2*n))).2
  have len := Nat.le_trans (Nat.le_of_eq a.arcs.length) le
  have r := Nat.le_trans (pass_work k n u (limit k n u).out z.arcs)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  have v := Nat.add_le_add (tick_work k n p) (timesIndex_work k (Program.columns n) u)
  simp only [compile]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add v r) rep) _

end Orienteering.Binary
