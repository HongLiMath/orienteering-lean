import Orienteering.BinaryWords

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}


def plus : Nat → Word → Word → Bool → Eval Word
  | 0,_,_,c => ⟨[c],2⟩
  | k+1,x,y,c =>
    let d := carry (low x) (low y) c
    let r := plus k x.tail y.tail d.2
    ⟨d.1 :: r.out,r.work+16⟩

def minus : Nat → Word → Word → Bool → Eval (Word × Bool)
  | 0,_,_,c => ⟨([],c),2⟩
  | k+1,x,y,c =>
    let d := borrow (low x) (low y) c
    let r := minus k x.tail y.tail d.2
    ⟨(d.1 :: r.out.1,r.out.2),r.work+16⟩

def linear (k : Nat) := 16*k+2

theorem plus_work (k : Nat) (x y : Word) (c : Bool) :
    (plus k x y c).work = linear k := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [plus,ih,linear]; omega

theorem minus_work (k : Nat) (x y : Word) (c : Bool) :
    (minus k x y c).work = linear k := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [minus,ih,linear]; omega

theorem plus_value (a : Fits k xs) (b : Fits k ys) (c : Bool) :
    val (plus k xs ys c).out = val xs + val ys + digit c := by
  induction k generalizing xs ys c with
  | zero => simp [plus,val,a.base,b.base]
  | succ k ih =>
    simp only [plus,val,ih a.tail b.tail]
    have := carry_spec (low xs) (low ys) c
    have u := split_val xs
    have v := split_val ys
    omega

theorem minus_width (k : Nat) (x y : Word) (c : Bool) :
    (minus k x y c).out.1.length = k := by
  induction k generalizing x y c with
  | zero => rfl
  | succ k ih => simp only [minus,List.length_cons,ih]

theorem minus_value (a : Fits k xs) (b : Fits k ys) (c : Bool) :
    let z := (minus k xs ys c).out
    val z.1 + val ys + digit c = val xs + 2^k * digit z.2 := by
  induction k generalizing xs ys c with
  | zero => simp [minus,val,a.base,b.base]
  | succ k ih =>
    simp only [minus,val,Nat.pow_succ,Nat.mul_right_comm (2^k) 2]
    have h := ih a.tail b.tail (borrow (low xs) (low ys) c).2
    dsimp only at h
    have := borrow_spec (low xs) (low ys) c
    have u := split_val xs
    have v := split_val ys
    omega

theorem plus_eq (a : Fits k xs) (b : Fits k ys) :
    val (plus k xs ys false).out = val xs + val ys := plus_value a b false

theorem minus_eq (a : Fits k xs) (b : Fits k ys) :
    let z := (minus k xs ys false).out
    (z.2 = true ↔ val xs < val ys) ∧
    (val ys ≤ val xs → val z.1 = val xs - val ys) := by
  have e := minus_value a b false
  have w := val_lt (minus k xs ys false).out.1
  rw [minus_width] at w
  dsimp only at e ⊢
  cases q : (minus k xs ys false).out.2 <;> rw [q] at e <;>
    simp [digit] at e ⊢ <;> omega

end Orienteering.Binary
