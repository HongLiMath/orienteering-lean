import Orienteering.Switch

/-! A dual proof of the reversal bound. Process the pairs from left
to right, imposing equality at each pair by lowering the potential
with a cone. The pair list below puts the latest pair first. -/
namespace Orienteering.Transport
open DP
variable {V : Type} (I : Instance V) (a : V)

def dropAt (z : V × V) := I.d z.1 z.2 + I.d a z.2 - I.d a z.1
def dropSum := total (dropAt I a)
def span := total (fun z : V × V => I.d z.1 z.2)
def reverseGain := total (fun z : V × V => I.d a z.1 - I.d a z.2)

def After (R : Rat) (u : V) (zs : List (V × V)) :=
  ∀ z ∈ zs, I.d a z.1 + 3*R ≤ I.d a u

def Separated (R : Rat) (zs : List (V × V)) :=
  zs.Pairwise fun z w => I.d a w.1 + 3*R ≤ I.d a z.1

/-- Only the upper envelope at earlier demands is needed for the next
cone. The lower envelope applies at every vertex, even outside the window. -/
structure Potential (R : Rat) (zs : List (V × V)) (q : V → Rat) : Prop where
  lip : ∀ x y, q y - q x ≤ I.d x y
  upper : ∀ x, q x ≤ I.d a x
  lower : ∀ x, I.d a x - dropSum I a zs ≤ q x
  tight : ∀ z ∈ zs, q z.1 - q z.2 = I.d z.1 z.2
  earlier : ∀ u, After I a R u zs → ∀ z ∈ zs, q z.1 ≤ I.d a u - dropSum I a zs - R

theorem potential (R : Rat) (zs : List (V × V))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (sep : Separated I a R zs) :
    ∃ q, Potential I a R zs q := by
  induction zs with
  | nil =>
    refine ⟨I.d a,?_,fun _ => Rat.le_refl,?_,by simp,by simp⟩
    · intro x y
      have := I.triangle a x y
      grind
    · intro x
      simp only [dropSum,total]; grind
  | cons z zs ih =>
    obtain ⟨sz,sm⟩ := List.forall_mem_cons.mp sizes
    obtain ⟨prev,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨q,p⟩ := ih sm tail
    let H := dropSum I a zs
    let top := I.d a z.1 - H
    let cone := fun x => top - I.d z.1 z.2 + I.d z.2 x
    let f := fun x => if q x ≤ cone x then q x else cone x
    have smaller (x : V) : f x ≤ q x ∧ f x ≤ cone x := by unfold f; split <;> grind
    have lip (x y : V) : f y - f x ≤ I.d x y := by
      obtain ⟨hy,hh⟩ := smaller y
      have := p.lip x y
      have tri := I.triangle z.2 x y
      have le : cone y - cone x ≤ I.d x y := by unfold cone; grind
      change f y - (if q x ≤ cone x then q x else cone x) ≤ _
      split <;> grind
    have eq : dropSum I a (z::zs) = dropAt I a z + H := rfl
    have pos : 0 ≤ dropAt I a z := by
      have := I.triangle a z.2 z.1
      rw [I.symm z.2 z.1] at this
      unfold dropAt; grind
    have small : dropAt I a z ≤ 2*R := by
      have := I.triangle a z.1 z.2
      unfold dropAt; grind
    have apex : f z.1 = top := by
      have l : top ≤ q z.1 := p.lower _
      have e : cone z.1 = top := by unfold cone; rw [I.symm z.2 z.1]; grind
      unfold f
      split <;> grind
    have kept (w : V × V) (hw : w ∈ zs) : f w.1 = q w.1 := by
      have bound : q w.1 ≤ top - R := p.earlier z.1 prev w hw
      have := I.nonneg z.2 w.1
      have le : q w.1 ≤ cone w.1 := by unfold cone; grind
      exact if_pos le
    refine ⟨f,lip,fun x => Rat.le_trans (smaller x).1 (p.upper x),?_,?_,?_⟩
    · intro x
      have l : I.d a x - H ≤ q x := p.lower x
      have tri := I.triangle a z.2 x
      have e : I.d a x - (dropAt I a z + H) ≤ cone x := by
        unfold cone top dropAt
        grind
      rw [eq]
      unfold f
      split <;> grind
    · intro w hw
      have up := lip w.2 w.1
      rw [I.symm w.2 w.1] at up
      rcases List.mem_cons.mp hw with rfl | m
      · have b := (smaller w.2).2
        unfold cone at b
        rw [I.diag] at b
        grind
      · have t := p.tight w m
        have := (smaller w.2).1
        rw [kept w m] at up ⊢
        grind
    · intro u later w hw
      have dist := later z (.head _)
      have bound : top ≤ I.d a u - dropSum I a (z::zs) - R := by
        rw [eq]
        unfold top
        grind
      rcases List.mem_cons.mp hw with rfl | m
      · exact apex.symm ▸ bound
      · have old : q w.1 ≤ top - R := p.earlier z.1 prev w m
        have := I.nonneg z.1 z.2
        rw [kept w m]
        grind

end Orienteering.Transport
