import Orienteering.BitsPrices
import Orienteering.BitsLocate

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

variable {n m : Nat} {η limit high : Rat} {jobs : List Job}

theorem input_mono {q : Nat} (h : q ≤ n) : inputBits q b ≤ inputBits n b :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h h) h) _)

def gridBits (n b : Nat) :=
  n+2*b+1 + priceBits (inputBits n (n+b)) (3*n)

theorem Raw.local_bound (a : Raw b I) (sz : I.vertices.length ≤ n)
    (hi : Size (2*b+1) high) (pos : 0 ≤ high) (l : Size b limit) (d : Size b η) (le : m ≤ n) :
    ∀ r ∈ localPoints I A high limit η m, Size (gridBits n b) r := by
  intro r mem
  unfold localPoints at mem
  rcases List.mem_append.mp mem with fixed | moves
  · rcases List.mem_append.mp fixed with breaks | vertex
    · exact (a.breaks d le breaks).mono (by unfold gridBits; omega)
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp vertex
      exact (l.div (a.prize x)).mono (by unfold gridBits; omega)
  · obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp moves
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    have time := moment_bound d le ht
    have g := (a.mono (Nat.le_add_left b n)).change_at time A e pos hi
    rw [PriceGrid.changeAt_eq] at g
    exact g.mono (by
      have := input_mono (b := n+b) sz
      unfold gridBits priceBits crossingBits
      omega)

theorem grid_bound (a : ∀ r ∈ jobs, Raw b r.data) (sz : ∀ r ∈ jobs, r.data.vertices.length ≤ n)
    (l : Size b limit) (d : Size b η) (le : m ≤ n) :
    ∀ r ∈ Param.grid jobs limit η m, Size (gridBits n b) r := by
  intro r mem
  have hi := top_bound l a
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Size.zero _
  rcases List.mem_append.mp mem with mid|last
  · have mem := (Param.in_core.mp mid).1
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp mem
    letI : DecidableEq q.U := q.eq
    exact (a q hq).local_bound (A := q.keep) (sz q hq) hi (top_nonnegative _ _) l d le _ h
  · obtain rfl := List.mem_singleton.mp last
    exact hi.mono (by unfold gridBits; omega)

end Orienteering.Bits
