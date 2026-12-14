import Orienteering.BinaryIncrements

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}

structure ZoneTable (V : Type) where
  allowed : List V
  vetted : List V
  near : List (V × V)

structure RegionData (k : Nat) (R : ZoneTable V) (Z : Zone V) : Prop where
  allowed : Flags k R.allowed Z.allowed
  vetted : Flags k R.vetted Z.vet
  near : Flags (k*k) R.near (fun e => Z.near e.1 e.2)

variable {R : ZoneTable V}

theorem flag_bit {X : Type} [DecidableEq X] {as : List X} {f : X → Bool}
    (d : Flags k as f) (x : X) : decide (x ∈ as) = f x :=
  Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (d.test x))

def free (qs : List (V × V)) (z : Charge V) :=
  qs.all fun e => !decide (e.1 ∈ z.members) && !decide (e.2 ∈ z.members)

theorem Matches.free_eq (d : Matches k w z s) (qs : List (V × V)) :
    free qs z = Discount.free qs s := by
  simp only [free,Discount.free,flag_bit d.mask]

def allowed (R : ZoneTable V) (e : V × V) :=
  decide (e.1 ∈ R.allowed) && decide (e.2 ∈ R.allowed)

theorem RegionData.allowed_eq (a : RegionData k R Z) (e : V × V) :
    Flow.allowed R e = Z.inside e := by
  simp only [Flow.allowed,Zone.inside,flag_bit a.allowed]

def accepts (T : Tables V) (R : ZoneTable V) (z : Charge V) :=
  T.vertices.all fun x => !decide (x ∈ z.members) ||
    (decide (x ∈ R.allowed) && decide (x ∈ R.vetted) &&
      T.vertices.all fun y => !decide (y ∈ z.members) || decide ((x,y) ∈ R.near))

theorem RegionData.accepts_eq (a : RegionData k R Z) (h : Data k T I B)
    (d : Matches k w z s) : accepts T R z = Z.acceptsBlock I s := by
  have b (x y : V) : decide ((x,y) ∈ R.near) = Z.near x y :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (a.near.test (x,y)))
  simp only [accepts,Zone.acceptsBlock,h.vertices,flag_bit d.mask,flag_bit a.allowed,
    flag_bit a.vetted,b]

end Flow

end Orienteering.Binary
