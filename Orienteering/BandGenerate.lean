import Orienteering.BandSharedTotal

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

/-- The operation supplied to this loop builds one pair or one
list cell. The old suffix is shared. -/
def prepend (f : V → U) (tail : List U) : List V → Result (List U)
  | [] => ⟨tail,1⟩
  | z::zs =>
    let p := prepend f tail zs
    ⟨f z::p.out, p.work+4⟩

theorem prepend_eq (f : V → U) (tail : List U) (zs : List V) :
    (prepend f tail zs).out = zs.map f ++ tail ∧
      (prepend f tail zs).work = zs.length*4 + 1 := by
  induction zs with
  | nil => simp [prepend]
  | cons v vs ih =>
    simp only [prepend,List.map_cons,List.cons_append,ih.1,ih.2,List.length_cons,Nat.add_mul]
    simp only [true_and]

def productRows (f : V → U → W) (ys : List U) : List V → Result (List W)
  | [] => ⟨[],1⟩
  | z::zs =>
    let p := productRows f ys zs
    let q := prepend (f z) p.out ys
    ⟨q.out,p.work+q.work+3⟩

theorem product_eq (f : V → U → W) (ys : List U) (xs : List V) :
    (productRows f ys xs).out = xs.flatMap (fun v => ys.map (f v)) ∧
      (productRows f ys xs).work = xs.length*(ys.length*4+4)+1 := by
  induction xs with
  | nil => simp [productRows]
  | cons v vs ih =>
    simp only [productRows,List.flatMap_cons,(prepend_eq ..).1,(prepend_eq ..).2,
      ih.1,ih.2,List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [true_and]
    omega

def enumerate (vs : List V) : Nat → Result (List (List V))
  | 0 => ⟨[[]],3⟩
  | k+1 =>
    let p := enumerate vs k
    let q := productRows List.cons p.out vs
    ⟨[]::q.out,p.work+q.work+3⟩

def wordCost (n : Nat) : Nat → Nat
  | 0 => 3
  | k+1 => wordCost n k + (n*(listBound n k*4+4)+1)+3

theorem enumerate_eq (vs : List V) (k : Nat) :
    (enumerate vs k).out = words vs k ∧ (enumerate vs k).work ≤ wordCost vs.length k := by
  induction k with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ k ih =>
    simp only [enumerate,words,wordCost,(product_eq ..).1,(product_eq ..).2,ih.1]
    refine ⟨trivial,Nat.add_le_add ?_ (Nat.le_refl _)⟩
    exact Nat.add_le_add ih.2 (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ (words_size ..)) (Nat.le_refl _))) (Nat.le_refl _))

theorem word_poly {f : Nat → Nat} (p : Poly f) (k : Nat) :
    Poly (fun n => wordCost (f n) k) := by
  induction k with
  | zero => exact constant 3
  | succ k ih => exact (ih.plus ((p.times
      (((list_poly p k).times (constant 4)).plus (constant 4))).plus (constant 1))).plus (constant 3)

end Generate

end Orienteering.Discount.Carve.Band.Boundary
