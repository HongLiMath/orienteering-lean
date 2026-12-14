import Orienteering.BinaryGroupList

namespace Orienteering.Binary

namespace Movement
open Bits Growth Flow
open Discount (Group Zone Trip)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Motion)
variable {k m n b c j l i w H N P J D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L : Rat} {p q : Fraction}
    {x : V} {flags : List V} {A : V → Bool} {R : ZoneTable V}
    {qs es : List (V × V)} {job : Group V} {jobs : List (Group V)}
    {layout : Layout V} {π : Fraction × Fraction} {θ : Rat × Rat}
variable {r : Job V} {rs : List (Job V)} {U W : Motion V}

/-- Only windows and the fixed links between them are read during a
change of paths. The junction and distance data are used in later stages. -/
inductive Schedule (V : Type) where
  | stop
  | gap (rest : Schedule V)
  | win (jobs : List (Job V)) (links : List (V × V)) (rest : Schedule V)

inductive Follows (k : Nat) : Schedule V → Layout V → Prop where
  | stop {x a} : Follows k .stop (.stop x a)
  | gap {g s d} : Follows k s d → Follows k (.gap s) (.gap g d)
  | win {x js jobs es devs axis s d} : Paired (Specifies k) js jobs → Follows k s d →
      Follows k (.win js es s) (.win x jobs es devs axis d)

def change (T : Tables V) (k b c l n j : Nat) (flags : List V) (x : V)
    (p : Fraction) (π : Fraction × Fraction) : Schedule V → Eval (Motion V)
  | .stop => ⟨⟨[],[],[]⟩,scale k⟩
  | .gap s =>
    let v := change T k b c l n j flags x p π s
    ⟨v.out,v.work+scale k*4⟩
  | .win js es s =>
    let u := groups T k b c l n j flags x p π js
    let v := change T k b c l n j flags x p π s
    glue k u es v

variable {s : Schedule V}

theorem change_spec (h : Data k T I B) (u : Holds c p L)
    (f : Forest.Flags k flags A) (d : Forest.Two b π θ) (pos : 0 ≤ θ.1) (ord : θ.1 ≤ θ.2)
    (sz : I.vertices.length ≤ n) (a : Follows k s layout) (e : layout.units ≤ l)
    (x : V) (j i : Nat) :
    let y := change T k b c l n j flags x p π s
    let z := Evaluation.changeLayout I A x θ.1 θ.2 L n l j i layout
    y.out = z.out ∧
      y.work ≤ scale k*z.work+layout.groups.length*endpointsCost k b c I.vertices.length l n j := by
  induction a with
  | stop => exact ⟨rfl,by simp [change,Evaluation.changeLayout,Layout.groups]⟩
  | gap _ ih =>
    obtain ⟨eq,w⟩ := ih e
    simp only [change,Evaluation.changeLayout,Layout.groups,eq,true_and,Nat.mul_add]
    omega
  | @win y js jobs es devs axis s d₀ z _ ih =>
    simp only [Layout.units,Layout.groups,List.flatMap_append,List.length_append] at e
    have t := groups_spec h u f d pos ord sz z
      (by omega : (jobs.flatMap Group.qs).length ≤ l) x j i
    simp only [Layout.groups,List.length_append,Nat.add_mul]
    exact glue_spec t (ih (by unfold Layout.units;omega)) es
end Movement

end Orienteering.Binary
