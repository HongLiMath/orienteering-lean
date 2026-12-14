import Orienteering.BitsDyad
import Orienteering.ParamSearch

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

/-- A family of affine functions sharing a denominator for both coefficients.
The range determines where the identity holds, but does not enter the
bound on the coefficients. -/
def Affine (D b k : Nat) (w : Range) (f : Rat → Rat) :=
  ∃ m c : Rat, Dyad D b k m ∧ Dyad D b k c ∧ ∀ z, In w z → f z = m*z+c

theorem Affine.const (w : Range) (h : Dyad D b k x) :
    Affine D b k w (fun _ => x) :=
  ⟨0,x,Dyad.zero ..,h,fun z _ => by grind⟩

theorem Affine.restrict (a : Affine D b k w f) (sub : Within v w) : Affine D b k v f := by
  obtain ⟨m,c,i,j,h⟩ := a
  exact ⟨m,c,i,j,fun z p => h z (sub.inside p)⟩

theorem Affine.congr (a : Affine D b k w f) (e : ∀ z, In w z → g z = f z) :
    Affine D b k w g := by
  obtain ⟨m,c,i,j,h⟩ := a
  exact ⟨m,c,i,j,fun z p => (e z p).trans (h z p)⟩

theorem Affine.mono (a : Affine D b k w f) (l : k ≤ j) : Affine D b j w f := by
  obtain ⟨m,c,i,j,h⟩ := a
  exact ⟨m,c,i.mono l,j.mono l,h⟩

theorem Affine.next (a : Affine D b k w f) : Affine D b (k+1) w f := a.mono (Nat.le_succ _)

theorem Affine.add (a : Affine D b k w f) (e : Affine D b k w g) :
    Affine D b (k+1) w (fun z => f z + g z) := by
  obtain ⟨m,c,i,j,h⟩ := a
  obtain ⟨n,d,p,q,l⟩ := e
  exact ⟨m+n,c+d,i.add p,j.add q,fun z t => by dsimp only; rw [h z t,l z t]; grind⟩

theorem Affine.sub (a : Affine D b k w f) (e : Affine D b k w g) :
    Affine D b (k+1) w (fun z => f z - g z) := by
  obtain ⟨m,c,i,j,h⟩ := a
  obtain ⟨n,d,p,q,l⟩ := e
  exact ⟨m-n,c-d,i.sub p,j.sub q,fun z t => by dsimp only; rw [h z t,l z t]; grind⟩

theorem Affine.halve (a : Affine D b k w f) :
    Affine D b (k+1) w (fun z => f z / 2) := by
  obtain ⟨m,c,i,j,h⟩ := a
  exact ⟨m/2,c/2,i.halve,j.halve,fun z p => by dsimp only; rw [h z p]; grind⟩

theorem Affine.linear (a : Affine D b k w f) : Linear w f := by
  obtain ⟨m,c,_,_,h⟩ := a
  exact ⟨m,c,h⟩

end Orienteering.Bits
