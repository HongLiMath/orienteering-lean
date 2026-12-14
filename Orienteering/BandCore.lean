import Orienteering.BandMargins

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {B U : Rat}

structure Border (I : Instance V) (a : V) (t B U : Rat)
    (x y : V) (xs pre post : List V) : Prop where
  start : B ≤ I.d a x
  finish : I.d a y ≤ U
  before : ∀ z ∈ pre, I.d a z < B
  after : ∀ z ∈ post, U < I.d a z
  first : ∀ z ∈ route x y xs, I.d a z < B → I.d x z ≤ t
  last : ∀ z ∈ route x y xs, U < I.d a z → I.d z y ≤ t

theorem isolate (nn : 0 ≤ R) (lim : Strip.Limited I a R vs)
    (sel : Selection I a R vs qs) (ne : 0 < qs.length) (room : R < H)
    (left : Quiet I a t H B vs) (right : Quiet I a t H U vs)
    (range : ∀ e ∈ qs, B+R ≤ I.d a e.1 ∧ I.d a e.1+R ≤ U) :
    ∃ x y xs pre post, vs = pre ++ route x y xs ++ post ∧
      Border I a t B U x y xs pre post ∧ Selection I a R (route x y xs) qs := by
  let P := fun z => B ≤ I.d a z ∧ I.d a z ≤ U
  have keep : ∀ e ∈ qs, P e.1 ∧ P e.2 := by
    intro e m
    obtain ⟨l,r⟩ := range e m
    have cap := lim e (sel.mem e m) (sel.bad e m)
    have upper := I.triangle a e.1 e.2
    have lower := I.triangle a e.2 e.1
    rw [I.symm e.2 e.1] at lower
    unfold P
    grind
  obtain ⟨x,y,xs,pre,post,rfl,low,high,px,py,inside⟩ := trim_exact P sel.mem keep ne
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil qs (List.ne_nil_of_length_pos ne)
  obtain ⟨lo,hi⟩ := order_outside nn lim low high
    (ends_mem (inside e m)).1 (range e m).1 (range e m).2
  have sub : List.IsInfix (route x y xs) (pre ++ route x y xs ++ post) := ⟨_,_,rfl⟩
  have compact := sub_limit lim sub
  exact ⟨x,y,xs,pre,post,rfl,⟨px.1,py.2,lo,hi,
    fun _ m => left_ball nn compact room (left.sub sub) px.1 m,
    fun _ m => right_ball nn compact room (right.sub sub) py.2 m⟩,
    ⟨inside,sel.bad,sel.spaced⟩⟩

/-- A single bound on projection width implies the metric condition for
the interpolation procedure, even at a truncated boundary. -/
theorem central {pre post : List V} {W : Rat}
    (h : Border I a t B U x y xs pre post) (nn : 0 ≤ R)
    (lim : Strip.Limited I a R (route x y xs))
    (width : 2*(U-B+R) ≤ W) (enough : R ≤ W) :
    ∀ z ∈ route x y xs, I.d x z ≤ W :=
  narrow (W:=U-B) nn lim h.start (by have := h.finish; grind) width enough

end Orienteering.Discount.Carve.Band
