import Orienteering.RingBounds

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {Z : List V}
open Batch

def Marked (jobs : List (Group V)) (walks : Group V → List (V × V)) (base : V → Bool) :=
  ∀ j ∈ jobs, ∀ e ∈ walks j, base e.1 ∧ base e.2

theorem suitable (w : Large I (run I A lam).periods jobs walks Z (2*g) b)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (marked : Marked jobs walks base) :
    Suitable I A lam t g base b := by
  obtain ⟨j,m,e,n,ne⟩ := w.cross
  obtain ⟨a,d⟩ := marked j m e n
  refine ⟨w.listed,⟨_,_,merged j m e n,ne⟩,?_,w.wide⟩
  cases h : b.mask e.1 with
  | true => exact ⟨_,h,a⟩
  | false => exact ⟨e.2,by grind,d⟩

def avoidMarks (Z : List V) (fs : List (Frame V)) (rings : List (Ring V)) :=
  ∀ b ∈ earned fs (allSides rings), touches b (walk rings) ∧ ∀ v ∈ Z, ¬b.mask v

theorem from_many (fixed : A u = true) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (s : Sites I A base g t k rad points)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (marked : Marked jobs walks base)
    (many : Many I (run I A lam).periods jobs walks Z (2*g) (points.length*points.length + 2*n)) :
    ∃ rings ∈ menu I A lam g base n, rings.length = n ∧
      ValidRings I A lam t g k (2*rad) base rings ∧
      avoidMarks Z (run I A lam).periods rings := by
  obtain ⟨pack,large,apart,ok⟩ := many
  obtain ⟨rs,m,eq,valid,sub⟩ := select_rings fixed pos tp gp s
    (fun _ c => suitable (ok _ c) merged marked) apart (Nat.le_of_lt large)
  refine ⟨rs,m,eq,valid,?_⟩
  intro b mb
  obtain ⟨touch,h,mh,inc,_⟩ := valid.claimed pos mb
  exact ⟨touch,fun v k l => (ok _ (sub h mh)).avoids v k (inc v l)⟩


end Reserve

end Orienteering.Discount
