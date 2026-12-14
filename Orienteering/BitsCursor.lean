import Orienteering.BitsRoot

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

structure Data (D b : Nat) (I : Instance V) (t : Rat) : Prop where
  pos : 0 < D
  den : D ≤ 2^b
  dist : ∀ x y, Scale D b (I.d x y)
  prize : ∀ x, Scale D b (I.w x)
  time : Scale D b t

/-- Quantitative form of Param.Regular. All fields use the same depth. -/
structure Prefix (D b k : Nat) (w : Range) (P : Rat → Cursor V) : Prop where
  same : ∀ x y, In w x → In w y → Same (P x).state (P y).state
  age : ∀ x, Affine D b k w (fun z => (P z).state.age x)
  cash : ∀ x, Affine D b k w (fun z => (P z).state.cash x)
  time : Affine D b k w (fun z => (P z).time)

omit [DecidableEq V] in
theorem Prefix.regular (h : Prefix D b k w P) : Regular w P :=
  ⟨h.same,fun x => (h.age x).linear,fun x => (h.cash x).linear,h.time.linear⟩

omit [DecidableEq V] in
theorem Prefix.mono (h : Prefix D b k w P) (le : k ≤ j) : Prefix D b j w P :=
  ⟨h.same,fun x => (h.age x).mono le,fun x => (h.cash x).mono le,h.time.mono le⟩

omit [DecidableEq V] in
theorem Prefix.restrict (a : Prefix D b k w P) (sub : Within v w) : Prefix D b k v P :=
  ⟨fun x y m n => a.same x y (sub.inside m) (sub.inside n),
    fun x => (a.age x).restrict sub,fun x => (a.cash x).restrict sub,a.time.restrict sub⟩

omit [DecidableEq V] in
theorem Prefix.congr (a : Prefix D b k w P) {r : Rat → Cursor V}
    (e : ∀ x, In w x → r x = P x) : Prefix D b k w r := by
  constructor
  · intro x y m n
    rw [e x m,e y n]
    exact a.same x y m n
  · exact fun z => (a.age z).congr (fun x m => by simp only [e x m])
  · exact fun z => (a.cash z).congr (fun x m => by simp only [e x m])
  · exact a.time.congr (fun x m => by simp only [e x m])

theorem Data.initial (a : Data D b I t) (A : V → Bool) (w : Range) :
    Prefix D b 0 w (execute I A t 0) := by
  refine ⟨fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ => Affine.const _ (Dyad.zero ..),?_,
    Affine.const _ (Dyad.base a.time)⟩
  intro x
  refine ⟨I.w x,0,Dyad.base (a.prize x),Dyad.zero ..,?_⟩
  intro z _
  simp [execute,replay,start,Rat.add_zero,Rat.mul_comm]

omit [DecidableEq V] in
theorem Prefix.eval (a : Prefix D b k w P) (d : Data D b I t) (i : Term V) :
    Affine D b (k+3) w (fun z => evalTerm I (P z) i) := by
  have gap (x y : V) : Affine D b (k+2) w (fun z => (P z).state.gap I x y) :=
    ((Affine.const _ ((Dyad.base (d.dist x y)).mono (Nat.zero_le k))).sub
      (a.age x)).sub (a.age y).next
  cases i with
  | zero => exact Affine.const _ (Dyad.zero ..)
  | clock => exact a.time.mono (by omega)
  | cash x => exact (a.cash x).mono (by omega)
  | gap x y => exact (gap x y).next
  | halfGap x y => exact (gap x y).halve

end Orienteering.Bits
