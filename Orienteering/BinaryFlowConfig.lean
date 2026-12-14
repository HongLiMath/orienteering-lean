import Orienteering.BinaryPivotPoly

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}

structure Config (V E : Type) where
  arcs : List E
  active : List (Charge V)
  top : List (Charge V)
  values : Values E

/-- The correspondence concerns the surviving occurrences. Their common
denominator is bounded separately, using the number of moves so far. -/
structure Aligned (k n b : Nat) (q : Config V E) (s : Discount.State V E) : Prop where
  arcs : q.arcs = s.es
  active : Paired (Matches k b) q.active s.bs
  top : Paired (Matches k b) q.top s.top
  count : s.bs.length ≤ n
  short : q.values.length ≤ n
  rep : ∀ e ∈ s.es, Represents (fetch k n q.values e).out (s.w e)

variable {cfg : Config V E}

omit [DecidableEq V] in
theorem Aligned.values (a : Aligned k n b cfg state) (v : Weights n c state) :
    Fits k n c cfg.values state.es state.w :=
  ⟨a.short,fun e m => ⟨a.rep e m,v.arc e m⟩⟩

theorem paired_find {X Y : Type} {us : List X} {vs : List Y}
    {d : X → Bool} {a : Y → Bool} {P : X → Y → Prop} (h : Paired P us vs)
    (e : ∀ x y, P x y → d x = a y) :
    Forest.Maybe P (us.find? d) (vs.find? a) := by
  induction h with
  | nil => exact .none
  | cons z _ ih =>
    simp only [List.find?_cons,e _ _ z]
    split
    · exact .some z
    · exact ih

def keep (T : Tables V) (z y : Charge V) :=
  !(T.vertices.all (fun x => !(decide (x ∈ y.members)) || decide (x ∈ z.members)))

theorem keep_spec (u : Data k T I B) (p : Matches k b z s) (a : Paired (Matches k b) ts ds) :
    Paired (Matches k b) (ts.filter (keep T z)) (ds.filter (Discount.keep I s)) := by
  apply filter_pair a
  intro x y t
  simp only [keep,u.vertices,Discount.keep,flag_bit t.mask,flag_bit p.mask]
end Rounding

end Flow

end Orienteering.Binary
