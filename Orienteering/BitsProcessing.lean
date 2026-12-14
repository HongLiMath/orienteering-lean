import Orienteering.BitsRate

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

variable {z z' : Discount.State V E} {I : Instance V}

/-- After a contraction, the surviving weights are a sublist of the
previous weights. After a move, the blocks are unchanged. -/
structure RoundingBounds (n b c : Nat) (z : Discount.State V E) : Prop where
  keys : Weights n c z
  blocks : z.bs.length ≤ n
  prices : ∀ r ∈ z.bs, Size b r.weight

theorem RoundingBounds.mono (a : RoundingBounds n b c z) (t : c ≤ j) :
    RoundingBounds n b j z := ⟨a.keys.mono t,a.blocks,a.prices⟩

theorem RoundingBounds.next [DecidableEq V] [DecidableEq E]
    (a : RoundingBounds n b c z) (go : Discount.State.next I ends f z = some z') :
    RoundingBounds n b (c+stepBits n) z' := by
  have keys := a.keys.next go
  unfold Discount.State.next at go
  split at go
  · cases go
    exact ⟨keys,Nat.le_trans (List.length_filter_le ..) a.blocks,
      fun r mem => a.prices r (List.mem_filter.mp mem).1⟩
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp go
  exact ⟨keys,a.blocks,a.prices⟩

theorem RoundingBounds.process [DecidableEq V] [DecidableEq E]
    (a : RoundingBounds n b c z) (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (m j k : Nat) : RoundingBounds n b (c + k*stepBits n)
      (Recovery.Rounding.process m j I ends f z k).out := by
  induction k generalizing z c with
  | zero => simpa [Recovery.Rounding.process] using a
  | succ k ih =>
    rw [Recovery.Rounding.process,Nat.succ_mul]
    dsimp only
    split
    · exact a.mono (by omega)
    next u go =>
      rw [Recovery.Rounding.advance_eq] at go
      exact (ih (a.next go)).mono (by omega)

theorem RoundingBounds.rate [DecidableEq V] [DecidableEq E] (a : RoundingBounds n b c z)
    (I : Instance V) (ends : E → V × V) (h : ∀ e, Size j (f e))
    (dir : direction (wiring I z.top ends) z.es z.w = some d) :
    Size (rateBits n (b+j)) (Discount.rate ends f z.es z.bs z.w d) :=
  rate_bound ends (fun e => (h e).mono (Nat.le_add_left ..))
    (fun r m => (a.prices r m).mono (Nat.le_add_right ..)) a.keys.size a.blocks z.w
    (direction_bound dir a.keys.size)

theorem RoundingBounds.input (len : es.length ≤ n) (sz : bs.length ≤ n)
    (q : ∀ r ∈ bs, Size b r.weight) (T : Nat) :
    RoundingBounds n b T (⟨es,bs,[],fun _ => amount T⟩ : Discount.State V E) :=
  ⟨uniform_weights _ (amount_size T) len bs,sz,q⟩

end Orienteering.Bits
