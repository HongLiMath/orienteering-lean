import Orienteering.BandFlowPart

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

open Transport

def remaining (I : Instance V) (a x y : V) (qs H : List (V × V)) :=
  span I qs/8 + (total (metric I) H - (I.d a y-I.d a x) - span I qs/2)

def apartSpan (I J : Instance V) (x y : V) (qs H : List (V × V)) :=
  span I qs - span I (central J x y qs H)

theorem apart_nonneg (I J : Instance V) (x y : V) (qs H : List (V × V)) :
    0 ≤ apartSpan I J x y qs H := by
  have le : span I (central J x y qs H) ≤ span I qs :=
    skip_nonneg _ _ (fun _ _ => I.nonneg _ _)
  unfold apartSpan
  grind

private theorem add_back {s z h d b w : Rat}
    (len : d+2*s-b ≤ h) (eq : b=z-w) (dev : z ≤ 2*(z+w)) :
    s/8 + 3*((s-z)/2) ≤ s/8+(h-d-s/2) := by
  have := Rat.div_mul_cancel (a:=s-z) (b:=2) (by decide)
  have := Rat.div_mul_cancel (a:=s) (b:=2) (by decide)
  grind

theorem apart_gain (I J : Instance V) (pair : Paired (requests x y qs) ts)
    (size : ∀ e ∈ qs, I.d e.1 e.2 ≤ R) (sep : Separated I a R qs)
    (dev : ∀ e ∈ qs, 2*(I.d a e.2-I.d a e.1) < I.d e.1 e.2) :
    let H := arcs ts
    span I qs/8 + 3*(apartSpan I J x y qs H/2) ≤ remaining I a x y qs H := by
  intro H
  have sub : (central J x y qs H).Sublist qs := List.filter_sublist
  have tight := Transport.discount I a (zs:=central J x y qs H)
    (fun e m => dev _ (sub.subset m))
  exact add_back (split_reversal I J pair size sep) tight.1 tight.2

theorem remaining_ge (I J : Instance V) (a x y : V) (qs es : List (V × V))
    (extra : span I qs/8 + 3*(apartSpan I J x y qs es/2) ≤ remaining I a x y qs es) :
    span I qs/8 ≤ remaining I a x y qs es := by
  have := apart_nonneg I J x y qs es
  have := Rat.div_mul_cancel (a:=apartSpan I J x y qs es) (b:=2) (by decide)
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
