import Orienteering.BinaryRetype

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}

variable {X : Type} {F : X → Eval Bool} {G : X → Bool} {us : List X}


def onLeft (T : Tables V) (k : Nat) (s x y z : V) :=
  let a := lookup k (s,x) T.dist
  let b := lookup k (s,y) T.dist
  let c := lookup k (s,z) T.dist
  let w := k+k+1+1
  let u := radd w c.out c.out
  let v := radd w a.out b.out
  let t := atMost w u.out v.out
  (⟨t.out,a.work+b.work+c.work+u.work+v.work+t.work+8⟩ : Eval _)

def leftCost (k : Nat) :=
  let w := k+k+1+1
  3*readCost k + 2*addCost w + lessCost w + 10

theorem Data.left_eq (h : Data k T I B) (s x y z : V) :
    (onLeft T k s x y z).out = decide (2*I.d s z ≤ I.d s x+I.d s y) := by
  have u := (h.dist_holds s z).add (h.dist_holds s z) (Nat.le_refl _)
  have v := (h.dist_holds s x).add (h.dist_holds s y) (Nat.le_refl _)
  have a : 2*I.d s z = I.d s z+I.d s z := by grind
  rw [Bool.eq_iff_iff,decide_eq_true_eq,a]
  simp only [onLeft]
  exact u.le v

theorem Data.left_work (h : Data k T I B) (s x y z : V) :
    (onLeft T k s x y z).work ≤ leftCost k := by
  have a := h.dist_work s x
  have b := h.dist_work s y
  have c := h.dist_work s z
  have u := radd_work (k+k+1+1) (lookup k (s,z) T.dist).out (lookup k (s,z) T.dist).out
  have v := radd_work (k+k+1+1) (lookup k (s,x) T.dist).out (lookup k (s,y) T.dist).out
  simp only [onLeft,atMost,less_work,leftCost]
  omega

def oldList (T : Tables V) (k : Nat) (s : V) : Strip.State V → Eval (List V)
  | .start => ⟨[],1⟩
  | .finish => ⟨T.vertices,1⟩
  | .before x y | .after x y => keepIf (onLeft T k s x y) T.vertices

theorem Data.old_spec (h : Data k T I B) (s : V) (v : Strip.State V) :
    (oldList T k s v).out = Strip.past I s v ∧
    (oldList T k s v).work ≤ visitCost k (leftCost k) := by
  have t (x y : V) := (test_work (F := onLeft T k s x y)
    (fun z _ => h.left_work s x y z) h.size).1
  cases v with
  | start | finish => simp [oldList,Strip.past,h.vertices,visitCost]
  | before x y | after x y =>
    simp only [oldList,Strip.past,Strip.sides,h.vertices,keep_eq (h.left_eq s x y)]
    exact ⟨True.intro,t x y⟩

end Orienteering.Binary
