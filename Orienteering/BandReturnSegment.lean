import Orienteering.BandReturnAdvance

namespace Orienteering.Discount.Carve.Band.Returns
open DP
variable {V : Type} {I : Instance V} {x y z a u v w : V}
  {ls rs us ts vs xs ys : List V} {R c : Rat}

theorem peak_length (I : Instance V) (a x z w : V) (mid : List V)
    {p : V} (m : p = z ∨ p ∈ mid++[w])
    {d c : Rat} (dc : d ≤ c)
    (ret : 4*I.d a w+d ≤ 2*I.d a z+2*I.d a p+c) :
    2*I.d a w+2*I.d a p+d ≤ 2*length I x w mid+2*I.d a x+2*I.d a z+c := by
  rcases m with rfl|mem
  · have := direct_le I x w mid
    have := I.triangle a x w
    grind
  have t := via I mem a x
  grind

theorem segment (k : Nat) (fuel : rs.length ≤ k)
    (blocked : ¬ Scales.CanSeparate I a R ((ls++[x]) ++ rs))
    (top : ∀ v ∈ ls++[x], I.d a v ≤ I.d a z)
    (saved : Reserved I a R ((ls++[x]) ++ rs) (ls++[x]) c) :
    4*I.d a (last x rs) ≤ 2*distance I x rs + 2*I.d a x + 2*I.d a z + c := by
  induction k generalizing ls x z rs c with
  | zero =>
    have eq : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rs
    have t := top x (List.mem_append.mpr (.inr (.head _)))
    have := saved.1
    simp only [last,distance]
    grind
  | succ k ih =>
    have le := top x (List.mem_append.mpr (.inr (.head _)))
    cases rs with
    | nil =>
      have := saved.1
      simp only [last,distance]
      grind
    | cons y rs =>
      obtain ⟨mid,w,post,d,eq,next,dc,payment⟩ := advance blocked top saved
      obtain ⟨p,m,prev,after⟩ := peak I a z (mid++[w])
      have first : y ∈ mid++[w] := by
        cases mid with
        | nil => simp at eq; simp [eq.1]
        | cons e es => simp at eq; simp [eq.1]
      have lastHit : w ∈ mid++[w] := List.mem_append.mpr (.inr (.head _))
      have pay := peak_length I a x z w mid m dc (payment p (after y first) (after w lastHit))
      let pre := (ls++[x])++mid
      have loc : (ls++[x]) ++ y::rs = (pre++[w]) ++ post := by
        simp [eq,pre,List.append_assoc]
      have prefEq : (ls++[x]) ++ (mid++[w]) = pre++[w] := by simp [pre]
      rw [loc] at blocked
      rw [loc,prefEq] at next
      have high : ∀ v ∈ pre++[w], I.d a v ≤ I.d a p := by
        rw [← prefEq]
        intro v mv
        exact (List.mem_append.mp mv).elim (fun t => Rat.le_trans (top v t) prev) (after v)
      rw [eq,List.length_append,List.length_cons] at fuel
      have rest := ih (rs:=post) (by omega) blocked high next
      obtain ⟨len,endpt⟩ := join I x w mid post
      rw [eq,len,endpt]
      grind

end Orienteering.Discount.Carve.Band.Returns
