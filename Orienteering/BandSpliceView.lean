import Orienteering.BandSpliceTrace

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

variable {F G : Pairs V} {d : List V × V}

/-- A crossing of an arbitrary real quota in a promoted tree can be
read off from a consecutive pair of views, with vertex rewards counted
only once. The lower reward sets the price of the upper view. -/
def lower (J : Instance V) (d : List V × V) := value J (d.1.filter fun v => decide (v ≠ d.2))

theorem lower_eq (J : Instance V) (d : List V × V) :
    lower J d = rewardSet J (rest (members d.1) (one d.2)) := by
  unfold lower
  rw [Strip.same_value]
  have eq : members (d.1.filter fun v => decide (v ≠ d.2)) = rest (members d.1) (one d.2) := by
    funext v
    apply propext
    simp [members,rest,one]
  exact congrArg (rewardSet J) eq

def views (J : Instance V) (x y : V) (B : V → Bool) (l : Rat) (F G : Pairs V) :=
  let g := Growth.run J B l
  upViews J (plan J (J.d x) x y [] 0 [] F) g.periods g.last G

theorem find_view (mv : Insert J A F G u v) (fixed : A x) (y : V) (pos : 0 ≤ l)
    (cr : crosses J (Growth.run J A l).periods r (F,G)) :
    ∃ d ∈ views J x y A l F G, lower J d < r ∧ r ≤ value J d.1 := by
  have hist := (record J A pos).1
  have ord := (mv.promote hist fixed (Growth.connected J pos fixed)).2
  obtain ⟨lo,hi⟩ := cr
  rw [Strip.same_value] at lo hi
  obtain ⟨⟨U,z⟩,mem,high,low⟩ := cross_trace ord.trace lo hi
  rw [← Wood.views_eq] at mem
  obtain ⟨⟨ys,w⟩,m,eq⟩ := List.mem_map.mp mem
  cases eq
  refine ⟨(ys,w),m,?_,?_⟩
  · rw [lower_eq]; exact low
  rw [Strip.same_value]; exact high

theorem priced_view (mv : Insert J A F G u v) (par : Euler.Parity x y F)
    (paths : Anchored J A F anchors) (fixed : A x)
    (incl : ∀ z, A z = true → z ∈ route x y xs) (pos : 0 ≤ l)
    (lg : Ledger J A l (Growth.run J A l).periods (Growth.run J A l).last rows)
    (mem : d ∈ views J x y A l F G) :
    let fs := (Growth.run J A l).periods
    ∃ w ∈ step J x y A l F G, value J d.1 ≤ reward J x y w ∧
      length J x y w ≤ 2*length J x y xs + 4*l*(lower J d - reward J x y xs) +
        surcharge J rows fs x y xs + charge J fs anchors F := by
  intro fs
  let b := plan J (J.d x) x y [] 0 [] F
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  obtain ⟨cut,ord⟩ := mv.promote hist fixed span
  have m := List.mem_map_of_mem (f:=fun z : List V × V => (members z.1,z.2)) mem
  unfold views upViews at m
  dsimp only at m
  rw [Wood.views_eq] at m
  obtain ⟨mid,S,pt⟩ := Growth.Completion.during hist F span cut ord m
  have alloc := guarded_allocation _ F (lg.allocation hist (X:=vertices x y xs) incl)
  have bill := marked_comparison hist lg mid fixed span paths y xs alloc cut pt
  have conn : Gap.Spans (finish J F fs).graph d.1 (F ++ real J F fs d.1) :=
    ⟨mid.pres _ (tree hist F span).spanning,fun _ a _ c e => Window.all_edges a c e⟩
  have use := (build J par fixed).install Rat.le_refl
  obtain ⟨re,le⟩ := actual_price (J:=J) (b:=b) (p:=J.d x) use mid.pins conn
  refine ⟨b.choose J d.1 (real J F fs d.1),List.mem_map.mpr ⟨d,mem,rfl⟩,?_,?_⟩
  · unfold members at re
    rw [Strip.same_value,← re]
    exact b.valid J _ _
  rw [lower_eq]
  change length J x y (b.choose J d.1 (real J F fs d.1)) + (J.d x y-J.d x x) ≤
    2*Growth.cost J (real J F fs d.1) + (plan J (J.d x) x y [] 0 [] F).change J
      (J.d x y-J.d x x) (feeL x 0) (feeR y 0) at le
  rw [Whole.change] at le
  simp only [Rat.mul_zero,Rat.add_zero] at bill
  unfold charge
  dsimp only [fs] at le ⊢
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
