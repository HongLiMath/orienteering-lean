import Orienteering.BandPressure

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {gain : Rat}

/- With a full reversal, at least one eighth of the gain remains after
the grid, boundary repair, flow error and the required saving. -/
omit [DecidableEq V] in
theorem margin (pos : 0 < R) (big : R ≤ gain) (I : Instance V) (a x y : V) (xs : List V) :
    targetSaving I a R x y xs + 1016*beta R + gain/8 ≤ gain/2 := by
  have := scale_eq R
  have := Rat.div_mul_cancel (a:=gain) (b:=8) (by decide)
  have := Rat.div_mul_cancel (a:=gain) (b:=2) (by decide)
  have := Rat.div_mul_cancel (a:=R) (b:=3) (by decide)
  unfold targetSaving
  split <;> grind

def Barrier (I : Instance V) (x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (Z : Zone V) (ds : List (V × V)) (u v : V)
    (ys : List V) (gain : Rat) (m : Nat) :=
  let f := level J A x Z ds (m+1)
  let cost := fun l => 2*reference J Z (Growth.run J A l).periods ds u v ys
  let H := fun l => arcs (solve J x A l Z ds (m+1))
  let price := fun l rows =>
    Ledger J A l (Growth.run J A l).periods (Growth.run J A l).last rows
  let net := fun l rows => cost l - 2*slack J.d (J.vertices.flatMap rows) x y xs
  (reward I x y xs ≤ f 0 ∧ ∃ rows, price 0 rows ∧ gain/8 < net 0 rows) ∨
    ∃ l r, Consecutive (rates J A x m) l r ∧ 0 ≤ l ∧ l ≤ r ∧
      f l < reward I x y xs ∧ reward I x y xs ≤ f r ∧
      ((∀ rule ∈ rules (H l) (Growth.run J A l).periods,
        value J (larger J (H l) (Growth.run J A l).periods rule) < reward I x y xs) ∨
       ∃ rows, price l rows ∧ gain/8 < surcharge J rows (Growth.run J A l).periods x y xs + cost l) ∧
      ∃ rows, price r rows ∧ gain/8 < 4*l*(f r - reward I x y xs) + net r rows

private theorem zero_case {g s c d t e : Rat}
    (h : s+1016*t+g/8 ≤ g/2) (nn : 0 ≤ t)
    (b : g/2 < s+4*0*e-2*d+(c+1012*t)) : g/8 < c-2*d := by grind

private theorem left_case {g s c d t : Rat}
    (h : s+1016*t+g/8 ≤ g/2) (nn : 0 ≤ t)
    (b : g/2 < s+d+(c+1012*t)) : g/8 < d+c := by grind

private theorem right_case {g s c d t e : Rat}
    (h : s+1016*t+g/8 ≤ g/2)
    (b : g/2 < s+e-2*d+(c+1016*t)) : g/8 < e+(c-2*d) := by grind

theorem Pressure.barrier (pos : 0 < R) (big : R ≤ gain)
    (p : Pressure I a R x y xs J A Z ds u v ys gain (beta R) n) :
    Barrier I x y xs J A Z ds u v ys gain n := by
  have left := margin pos big I a x y xs
  have nn := (beta_small pos).1
  rcases p with ⟨hi,rows,lg,c⟩|⟨l,r,pair,nnl,lr,lo,hi,jump,rows,lg,c⟩
  · exact .inl ⟨hi,rows,lg,zero_case left nn c⟩
  refine .inr ⟨l,r,pair,nnl,lr,lo,hi,?_,rows,lg,right_case left c⟩
  rcases jump with miss|⟨other,ledger,b⟩
  · exact .inl miss
  exact .inr ⟨other,ledger,left_case left nn b⟩

theorem deficit_barrier (fail : Deficit sc I a R x y xs) (pos : 0 < R)
    (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (jumps : Strip.Small I a R (route x y xs))
    (lo : Quiet I a (beta R) (8*R) l (route x y xs))
    (hi : Quiet I a (beta R) (8*R) r (route x y xs))
    (start : I.d a x+beta R < l) (stop : r+beta R < I.d a y)
    (sel : Selection I a R (route x y xs) qs)
    (count : qs.length ≤ extra/2+1)
    (range : ∀ e ∈ qs, l+R ≤ I.d a e.1 ∧ I.d a e.1+R ≤ r)
    (large : ∃ e ∈ qs, beta R < I.d e.1 e.2)
    (big : R ≤ Transport.span I qs) :
    ∃ u v ys, Interior I a x y u v R (beta R) xs ys ∧ Selection I a R (route u v ys) qs ∧
      let J := common I (I.d a) x [u,v] (beta R) (beta_small pos).1
      let ds := requests u v qs
      let B := mark x y u v ds
      let Z := channel I (I.d a) u v (beta R) B
      Barrier I x y xs J B Z ds u v ys (Transport.span I qs) (ticks I.vertices.length) := by
  obtain ⟨nn,sm⟩ := beta_small pos
  obtain ⟨u,v,ys,d,s⟩ := locate pos nn sm lim jumps
    (envelope_bound nd (Rat.le_of_lt pos) jumps lim) lo hi start stop sel range large
  have short := raw_shortfall (I:=I) (a:=a) (x:=x) (y:=y) (xs:=xs) (k:=extra/2+1) pos
    (fun w m => fail.2.2.2 w (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))))))
  exact ⟨u,v,ys,d,s,(d.pressure nn pos nd lim s count short).barrier pos big⟩

end Orienteering.Discount.Carve.Band.Boundary
