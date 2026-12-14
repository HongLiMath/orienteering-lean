import Orienteering.BitsState

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {s : State V} {o : Offer V} {p : Cursor V}

structure Reading (D b k : Nat) (p : Cursor V) : Prop where
  state : Fields D b k p.state
  time : Dyad D b k p.time

omit [DecidableEq V] in
theorem Reading.mono (a : Reading D b k p) (le : k ≤ j) : Reading D b j p :=
  ⟨a.state.mono le,a.time.mono le⟩

theorem Reading.tick (a : Reading D b k p) (dist : ∀ x y, Scale D b (I.d x y)) :
    Reading D b (k+5) (Param.tick I p) := by
  unfold Param.tick
  split
  · exact a.mono (by omega)
  next o e =>
    split
    · have h := a.state.offer dist (chosen e).2.1
      exact ⟨a.state.step h,((a.time.mono (by omega)).sub h).next⟩
    · exact a.mono (by omega)

theorem Reading.replay (a : Reading D b 0 p) (dist : ∀ x y, Scale D b (I.d x y))
    (n : Nat) : Reading D b (5*n) (Param.replay I p n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ih.tick dist

theorem Data.start_at (a : Data D b I t) (A : V → Bool) (m : Size j x) :
    Reading (D*x.den) (b+j) 0 ⟨start I A x,t⟩ := by
  refine ⟨⟨fun v => Dyad.zero ..,?_⟩,Dyad.base (a.time.extend m.2)⟩
  intro v
  simp only [start,column_eq]
  rw [Rat.mul_comm]
  exact Dyad.base ((a.prize v).mul m.scale)

theorem Data.execute_at (a : Data D b I t) (A : V → Bool) (m : Size j x) (n : Nat) :
    Reading (D*x.den) (b+j) (5*n) (execute I A t n x) :=
  (a.start_at A m).replay (fun u v => (a.dist u v).extend m.2) n

theorem Data.sample_at (a : Data D b I t) (A : V → Bool) (m : Size j x) :
    Fields (D*x.den) (b+j) (5*(3*I.vertices.length)+1) (sample I A x t) := by
  have r := a.execute_at A m (3*I.vertices.length)
  unfold sample
  have eq := readout I ⟨start I A x,t⟩ (3*I.vertices.length)
  change probe I (start I A x) t _ = _ at eq
  rw [eq]
  exact r.state.advance r.time

theorem Data.term_size (a : Data D b I t) (A : V → Bool) (m : Size j x) (n : Nat)
    (i : Term V) : Size (b+j+2*(5*n+3)) (evalTerm I (execute I A t n x) i) := by
  have r := a.execute_at A m n
  exact (r.state.term (fun u v => (a.dist u v).extend m.2) r.time i).size
    (Nat.mul_pos a.pos (Nat.pos_of_ne_zero x.den_nz)) (prod_pow a.den m.2)

end Orienteering.Bits
