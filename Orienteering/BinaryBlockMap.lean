import Orienteering.BinaryRegret

namespace Orienteering.Binary

variable {X Y U W : Type} {k n b m : Nat}
  {xs : List X} {ys : List Y} {P : X → Y → Prop} {Q : U → W → Prop}


def visit (f : X → Eval U) : List X → Eval (List U)
  | [] => ⟨[],1⟩
  | x::xs =>
    let u := f x
    let v := visit f xs
    ⟨u.out::v.out,u.work+v.work+4⟩

def visitCost (n m : Nat) := n*(m+4)+1

theorem visit_work {f : X → Eval U} (h : ∀ x ∈ xs, (f x).work ≤ m) (l : xs.length ≤ n) :
    (visit f xs).work ≤ visitCost n m := by
  have a : (visit f xs).work ≤ xs.length*(m+4)+1 := by
    clear l
    induction xs with
    | nil => simp [visit]
    | cons x xs ih =>
      obtain ⟨t,v⟩ := List.forall_mem_cons.mp h
      have := ih v
      simp only [visit,List.length_cons,Nat.succ_mul xs.length]
      omega
  exact Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

theorem visit_pair {f : X → Eval U} {g : Y → W} (a : Paired P xs ys)
    (h : ∀ x y, P x y → Q (f x).out (g y)) :
    Paired Q (visit f xs).out (ys.map g) := by
  induction a with
  | nil => exact .nil
  | cons p _ ih => exact .cons (h _ _ p) ih

theorem visit_same {f : X → Eval U} {g : X → W} (h : ∀ x ∈ xs, Q (f x).out (g x)) :
    Paired Q (visit f xs).out (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp h
    exact .cons l (ih r)

def many (f : X → Eval (List U)) : List X → Eval (List U)
  | [] => ⟨[],1⟩
  | x::xs =>
    let u := f x
    let v := many f xs
    ⟨u.out++v.out,u.work+v.work+4*(u.out.length+1)⟩

def manyCost (n m k : Nat) := n*(m+4*(k+1))+1

theorem many_spec {f : X → Eval (List U)} {g : X → List W}
    (h : ∀ x ∈ xs, Paired Q (f x).out (g x) ∧ (f x).work ≤ m ∧ (g x).length ≤ k) :
    Paired Q (many f xs).out (xs.flatMap g) ∧
      (many f xs).work ≤ manyCost xs.length m k ∧ (xs.flatMap g).length ≤ xs.length*k := by
  induction xs with
  | nil => exact ⟨.nil,by simp [manyCost,many],by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨u,p,l⟩,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨v,a,b⟩ := ih t
    refine ⟨u.append v,?_,?_⟩
    · simp only [many,List.length_cons,Nat.succ_mul xs.length,manyCost,u.length]
      unfold manyCost at a
      omega
    · rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul xs.length]
      omega

end Orienteering.Binary
