import Orienteering.BinaryTick

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} {e : DP.Arc V} {es : List (DP.Arc V)}
  {net : Program.Network V} {A : List (Arc V)} {g : DP.Graph V}


structure Label (V : Type) where
  src : Nat
  dst : Nat
  emit : List V
  credit : Fraction
  fee : Fraction

structure Labelled (k : Nat) (w : Label V) (e : DP.Arc V) : Prop where
  src : w.src = e.src
  dst : w.dst = e.dst
  emit : w.emit = e.emit
  credit : Holds k w.credit e.credit
  fee : Holds k w.fee e.cost

variable {w : Label V} {ws : List (Label V)}

def assign (k n : Nat) (step : Fraction) (w : Label V) : Eval (Arc V) :=
  let t := roundUp k w.fee step (Program.columns n)
  ⟨⟨w.src,w.dst,t.out,w.emit,w.credit⟩,t.work+6⟩

theorem assign_edge (d : Labelled k w e) (s : Holds j q (Program.tick n x))
    (l : Program.columns n+j ≤ k) :
    Edge k (assign k n q w).out (Program.rounded n x e) :=
  ⟨d.src,d.dst,roundUp_eq d.fee s l,d.emit,d.credit.rep,d.credit.size⟩

def pass (k n : Nat) (step upper : Fraction) : List (Label V) → Eval (List (Arc V))
  | [] => ⟨[],1⟩
  | w::ws =>
    let z := pass k n step upper ws
    let ok := atMost (k+1) w.fee upper
    if ok.out then
      let a := assign k n step w
      ⟨a.out::z.out,z.work+ok.work+a.work+6⟩
    else ⟨z.out,z.work+ok.work+4⟩

theorem pass_copy (d : Paired (Labelled k) ws es) (s : Holds j q (Program.tick n x))
    (a : Holds k p (Program.limit n x)) (l : Program.columns n+j ≤ k) :
    Paired (Edge k) (pass k n q p ws).out
      ((es.filter fun e => decide (e.cost ≤ Program.limit n x)).map (Program.rounded n x)) := by
  induction d with
  | nil => exact .nil
  | @cons w e ws es h _ ih =>
    by_cases v : e.cost ≤ Program.limit n x
    · simp only [pass,h.fee.le a,if_pos v,List.filter_cons,decide_eq_true_eq,List.map_cons]
      exact .cons (assign_edge h s l) ih
    · simp only [pass,h.fee.le a,if_neg v,List.filter_cons,decide_eq_true_eq]
      exact ih

def passRate (k n : Nat) :=
  lessCost (k+1)+Program.columns n*roundRate k+16

theorem pass_work (k n : Nat) (p q : Fraction) (ws : List (Label V)) :
    (pass k n p q ws).work ≤ ws.length*passRate k n+1 := by
  induction ws with
  | nil => simp [pass]
  | cons w ws ih =>
    have z := roundUp_work k w.fee p (Program.columns n)
    rw [pass,List.length_cons,Nat.succ_mul ws.length]
    unfold passRate at *
    split <;> simp only [assign,atMost,less_work] <;> omega

end Orienteering.Binary
