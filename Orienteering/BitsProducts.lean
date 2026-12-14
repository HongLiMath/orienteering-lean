import Orienteering.BitsSearch
import Orienteering.BitsReplay
import Orienteering.PriceLocate

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {s : State V} {o : Offer V} {p : Cursor V}

open Growth.Param.PriceGrid
variable {e : Test V}

/-- The last division is evaluated literally. We bound its operands by
direct arithmetic, using the sharper affine bound only for the value
that may be retained for the next round. -/
def intermediates (x y i j r s : Rat) :=
  let f := i-j
  let g := r-s
  [x,y,i,j,r,s,f,g,y*f,x*g,y*f-x*g,f-g,root x y f g]

theorem products {i a r s : Rat} (hx : Size b x) (hy : Size b y)
    (hi : Size b i) (ha : Size b a) (hr : Size b r) (hs : Size b s) :
    ∀ u ∈ intermediates x y i a r s, Size (10*b+6) u := by
  have f := hi.sub ha
  have g := hr.sub hs
  have p := hy.mul f
  have q := hx.mul g
  have num := p.sub q
  have den := f.sub g
  have last := num.div den
  simp only [intermediates,List.forall_mem_cons,root]
  exact ⟨hx.mono (by omega),hy.mono (by omega),hi.mono (by omega),ha.mono (by omega),
    hr.mono (by omega),hs.mono (by omega),f.mono (by omega),g.mono (by omega),
    p.mono (by omega),q.mono (by omega),num.mono (by omega),den.mono (by omega),
    last.mono (by omega),by simp⟩

def roundTerms (I : Instance V) (A : V → Bool) (t : Rat) (w : Range) (k : Nat) (i a : Term V) :=
  let x := firstPoint w
  let y := secondPoint w
  let l := (runTo I A t k x).out
  let r := (runTo I A t k y).out
  intermediates x y (evalTerm I l i) (evalTerm I l a) (evalTerm I r i) (evalTerm I r a)

theorem Data.intermediates_size (a : Data D b I t) (A : V → Bool) (h : Endpoints j w)
    (n : Nat) (i r : Term V) :
    ∀ u ∈ roundTerms I A t w n i r, Size (10*(b+(3*j+4)+2*(5*n+3))+6) u := by
  simp only [roundTerms,runTo_eq]
  have x := h.first.mono (c := 3*j+4) (by omega)
  have y := h.second
  exact products (x.mono (by omega)) (y.mono (by omega)) (a.term_size A x n i)
    (a.term_size A x n r) (a.term_size A y n i) (a.term_size A y n r)

end Orienteering.Bits
