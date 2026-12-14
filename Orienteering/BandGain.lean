import Orienteering.BandLarge
import Orienteering.BandPieces

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Transport

theorem sum_lower (large : ∀ e ∈ qs, t < I.d e.1 e.2) :
    (qs.length:Rat)*t ≤ span I qs := by
  induction qs with
  | nil => simp only [List.length_nil,span,total]; grind
  | cons h qs ih =>
    obtain ⟨big,tail⟩ := List.forall_mem_cons.mp large
    specialize ih tail
    unfold span at ih ⊢
    rw [List.length_cons,Rat.natCast_add,Rat.add_mul,total]
    grind

theorem sum_member (I : Instance V) (m : e ∈ qs) : I.d e.1 e.2 ≤ span I qs :=
  one_le qs (fun _ _ => I.nonneg _ _) m

theorem Packed.enough (p : Packed I a R t k vs qs) (full : qs.length = k) :
    (k:Rat)*t ≤ span I qs := by
  rw [← full]
  exact sum_lower p.large

theorem Packed.fixed_flow [DecidableEq V] {ts : List (Trip V)}
    (p : Packed I a R t k (route x y xs) qs)
    (lim : Strip.Limited I a R (route x y xs))
    (h : Paired (requests x y qs) ts) :
    2*(I.d a y - I.d a x) + span I qs ≤ 2*total (metric I) (arcs ts) :=
  Paired.reversal I h a R (fun e m => lim e (p.mem e m) (p.bad e m)) p.spaced p.bad

/-- This dichotomy holds for the whole route, regardless of the number
of descents and without any bound on the diameter of the route. -/
theorem global_pairs (low : t < R) (room : 0 < k)
    (rad : Grid.Maximum I a (Grid.pairs (route x y xs)) R) :
    ∃ qs ∈ choices I k, requests x y qs ∈ demands I x y k ∧
      Pieces x y qs (steps x y xs) ∧ Packed I a R t k (route x y xs) qs ∧
      R ≤ span I qs ∧
      ((k:Rat)*t ≤ span I qs ∨ CoversPairs I a R (significant I a t (route x y xs)) qs) := by
  have pos := (Grid.Maximum.guessed I rad).2
  obtain ⟨qs,p,e,m,d⟩ := choose_max (Rat.le_of_lt pos) low room
    (show Strip.Hit I a R (route x y xs) from rad.hit)
  obtain ⟨l,r⟩ := listed I x y p.size
  exact ⟨qs,l,r,p.toSelection.simultaneous pos rad.bound,p,
    by rw [← d]; exact sum_member I m,p.cover.imp_left p.enough⟩

end Orienteering.Discount.Carve.Band
