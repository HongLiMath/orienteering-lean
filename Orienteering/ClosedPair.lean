import Orienteering.PrefixClaim

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

omit [DecidableEq V]

variable {r : Trip V} {w : V} {k δ : Rat}


def closed (w : V) (q r : Trip V) : List (V × V) :=
  (w,q.src) :: (q.arcs ++ (q.dst,r.dst) :: (backwards r.arcs ++ [(r.src,q.src),(q.src,w)]))

theorem closed_trail (w : V) (l : Trail q.src q.dst q.arcs) (u : Trail r.src r.dst r.arcs) :
    Trail w w (closed w q r) :=
  .cons (l.append (.cons (u.reverse.append (.cons (.cons (.nil _))))))

theorem closed_length (I : Instance V) (w : V) (q r : Trip V) :
    total (metric I) (closed w q r) = total (metric I) q.arcs + total (metric I) r.arcs +
      2 * I.d w q.src + I.d q.dst r.dst + I.d q.src r.src := by
  rw [closed,total,total_append,total,total_append,backwards_sum (metric I) I.symm]
  simp only [total,metric,I.symm r.src q.src,I.symm q.src w]
  grind

theorem closed_net [DecidableEq V] (w : V) (l : Trail q.src q.dst q.arcs)
    (u : Trail r.src r.dst r.arcs) (v : V) :
    total (divergence v) (closed w q r) = 0 := by
  rw [(closed_trail w l u).net]
  unfold divergence; dsimp only; grind

theorem touches_back (hit : touches b es) : touches b (backwards es) := by
  obtain ⟨e,m,k⟩ := List.any_eq_true.mp hit
  exact List.any_eq_true.mpr ⟨e.swap,List.mem_map.mpr ⟨_,List.mem_reverse.mpr m,rfl⟩,
    by simp [Prod.swap,Bool.or_comm] at k ⊢; exact k⟩

theorem closed_touch (w : V) (visit : touches b q.arcs ∨ touches b r.arcs) :
    touches b (closed w q r) := by
  rcases visit with l | u
  · obtain ⟨e,m,t⟩ := List.any_eq_true.mp l
    exact List.any_eq_true.mpr ⟨e,by simp [closed,m],t⟩
  obtain ⟨e,m,t⟩ := List.any_eq_true.mp (touches_back u)
  exact List.any_eq_true.mpr ⟨e,by simp [closed,m],t⟩

structure Close (I : Instance V) (k δ : Rat) (w : V) (q r : Trip V) : Prop where
  attach : I.d w q.src ≤ k
  first : I.d q.src r.src ≤ δ
  last : I.d q.dst r.dst ≤ δ

theorem Close.bounds [DecidableEq V] (l : Paid I fs g t base b q) (u : Paid I fs g t base c r)
    (h : Close I k δ w q r) :
    let hlen := total (metric I) (closed w q r)
    let rebate := 2 * (total Block.weight (credit fs q) + total Block.weight (credit fs r))
    hlen ≤ 2*g + 4*t + 2*k + 2*δ ∧ 2*rebate - hlen ≥ 2*g - 2*k - 2*δ := by
  have := l.refund
  have := u.refund
  have := l.lower
  have := u.lower
  have := l.upper
  have := u.upper
  obtain ⟨a,p,s⟩ := h
  rw [closed_length]
  grind


end Reserve

end Orienteering.Discount
