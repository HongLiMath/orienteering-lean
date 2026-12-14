import Orienteering.BitsReplay

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {s : State V} {o : Offer V} {p : Cursor V}

structure GrowthTrace (D b k : Nat) (I : Instance V) (r : Record V) : Prop where
  last : Fields D b k r.last
  stages : ∀ f ∈ r.periods, Fields D b k f.before ∧ Dyad D b k f.move.1
  offers : ∀ f ∈ r.periods, ∀ o ∈ Growth.offers I f.before, Dyad D b k o.1

theorem Fields.simulate (a : Fields D b k s) (dist : ∀ x y, Scale D b (I.d x y))
    (n : Nat) : GrowthTrace D b (k+5*n) I (Growth.simulate I s n) := by
  induction n generalizing s k with
  | zero => exact ⟨a,by simp [Growth.simulate],by simp [Growth.simulate]⟩
  | succ n ih =>
    rw [Growth.simulate]
    split
    · exact ⟨a.mono (by omega),by simp,by simp⟩
    next o e =>
      have m := a.offer dist (chosen e).2.1
      have g := ih (a.step (I := I) m)
      rw [show k+5*(n+1) = k+5+5*n by omega]
      refine ⟨g.last,?_,?_⟩
      · intro f h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨a.mono (by omega),m.mono (by omega)⟩
        · exact g.stages _ h
      · intro f h u mem
        rcases List.mem_cons.mp h with rfl|h
        · exact (a.offer dist mem).mono (by omega)
        · exact g.offers _ h _ mem

theorem Data.growth (a : Data D b I t) (A : V → Bool) (m : Size j x) :
    GrowthTrace (D*x.den) (b+j) (5*(3*I.vertices.length)) I (run I A x) := by
  have h := (a.start_at A m).state.simulate (I := I)
    (fun u v => (a.dist u v).extend m.2) (3*I.vertices.length)
  rwa [Nat.zero_add] at h

theorem Raw.growth (a : Raw b I) (A : V → Bool) (m : Size j x) :
    ∃ D, 0 < D ∧ D ≤ 2^(inputBits I.vertices.length b+j) ∧
      GrowthTrace D (inputBits I.vertices.length b+j) (5*(3*I.vertices.length)) I (run I A x) := by
  obtain ⟨D,d⟩ := a.data (Size.zero _)
  exact ⟨D*x.den, Nat.mul_pos d.pos (Nat.pos_of_ne_zero x.den_nz), prod_pow d.den m.2,
    d.growth A m⟩

end Orienteering.Bits
