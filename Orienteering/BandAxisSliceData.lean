import Orienteering.BandAxisDenseStrip

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Carve.Band Carve.Band.Boundary
variable {l r b σ γ δ : Rat} {u w : V} {e : V × V} {fs gs hs ds ts : Pairs V}

variable {S : Slice I a R l r x u v w y fs hs ts gs}
  {mid : List (Part V)} {ps : List (Part V)}

variable {plan₀ : Carve.Plan V} {A T₀ : V} {m₀ : Nat}

variable {fee : Rat} {o : List V}

variable {N : Nat}


theorem markers_bound (x y : V) (ps : List (Part V)) :
    (markers x y ps).length ≤ 2*ps.length := by
  induction ps with
  | nil => simp [markers,gaps]
  | cons a ps ih =>
    cases a with
    | gap e =>
      have h : (Search.ends x y e).length ≤ 2 := by
        unfold Search.ends
        split <;> split <;> simp
      change (Search.ends x y e ++ markers x y ps).length ≤ _
      rw [List.length_append,List.length_cons]
      omega
    | win =>
      change (markers x y ps).length ≤ _
      rw [List.length_cons]
      omega

def firstSize (K W k' : Nat) := 4+6*W+3*(W*K)+(W*K)*(k'+1)

def secondSize (K W k : Nat) := W*K*(k+1)

theorem WindowList.bounds (wl : WindowList c I a g R β fee K vs x y es ps ds) :
    (markers x y ps).length ≤ 8*windows ps := by
  have count := wl.size
  have h := markers_bound x y ps
  by_cases zero : windows ps = 0
  · rw [zero] at count
    have seq := wl.seq
    clear wl
    generalize windows ps * K = t₁ at seq
    cases seq with
    | done => simp [markers,gaps]
    | gap tr ne tail =>
      cases tail with
      | done => simp [markers,gaps,Search.ends]
      | gap => simp at count
      | win => simp at count
    | win => simp [windows] at zero
  omega

theorem WindowList.segment
    (wl : WindowList c I a g R β fee K (chain x es) x y es ps ds)
    (pos : 0 < R) (nd : (chain x es).Nodup)
    (lim : Strip.Limited I a R (chain x es)) (sm : Strip.Small I a R (chain x es))
    (nn : 0 ≤ β) (small : 5*β ≤ R) (nets : Nets c I g β k k' (chain x es))
    (count : windows ps ≤ W)
    (coarse : firstSize K W k' ≤ c.M) (fine : secondSize K W k ≤ c.U)
    (fnn : 0 ≤ fee) (room : (W:Rat)*fee ≤ (c.C:Rat)*g) :
    Segment c I a g β R k k' x y es ps ds (windows ps*K) := by
  have num := wl.size
  have totals := Nat.mul_le_mul_right K count
  have marker := markers_bound x y ps
  have sample := Nat.mul_le_mul_right (k'+1) totals
  unfold firstSize at coarse
  refine ⟨wl.seq,nd,lim,sm,nets,?_,wl.rank.order,by omega,by omega,
    Nat.le_trans (Nat.mul_le_mul_right (k+1) totals) fine,?_⟩
  · intro z mz
    have mem := wl.seq.inside mz
    exact ⟨⟨_,interior_contact (wl.clean z mz) mem pos nn small lim⟩,nets.radius z mem⟩
  exact Rat.le_trans wl.bill (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count) fnn) room)

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
