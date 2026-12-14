import Orienteering.CarveRoom
import Orienteering.CutGreedy

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Cuts

def chain (x : V) (es : List (V × V)) := x :: es.map Prod.snd

def Sparse (I : Instance V) (g : Rat) (k : Nat) (xs : List V) :=
  ∀ ys : List V, ys.Sublist xs → ys.length ≤ k+1 → Strip.along I.d ys < (k:Rat)*g

theorem sampled (sp : Sparse I g K (x::xs)) :
    (nextSamples I g x xs).length < K := by
  apply Nat.lt_of_not_le
  intro many
  obtain ⟨sub,apart⟩ := greedy_order I g x xs
  have len : ((nextSamples I g x xs).take K).length = K := by
    rw [List.length_take]; omega
  have upper := sp _ (((List.take_sublist K _).trans sub).cons₂ x)
    (by rw [List.length_cons,len]; exact Nat.le_refl _)
  have lower := variation_lower (far_take apart K)
  rw [len] at lower
  exact Rat.not_le.mpr upper lower

theorem along_last (I : Instance V) (xs : List V) (x y : V) :
    Strip.along I.d (xs ++ [x,y]) = Strip.along I.d (xs ++ [x]) + I.d x y := by
  induction xs with
  | nil => simp only [List.nil_append,Strip.along,Rat.add_zero,Rat.zero_add]
  | cons z xs ih =>
    cases xs with
    | nil => simp only [List.cons_append,List.nil_append,Strip.along,Rat.add_zero]
    | cons u us =>
      simp only [List.cons_append,Strip.along] at ih ⊢
      grind

theorem along_reverse (I : Instance V) (xs : List V) :
    Strip.along I.d xs.reverse = Strip.along I.d xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      rw [List.reverse_cons] at ih
      rw [List.singleton_append,along_last,ih,I.symm y x,Strip.along]
      grind

theorem Sparse.sub (d : Sparse I g K xs) {ys : List V} (m : ys.Sublist xs) :
    Sparse I g K ys := fun _ sub le => d _ (sub.trans m) le

theorem Sparse.rev (d : Sparse I g K xs) : Sparse I g K xs.reverse := by
  intro ys sub le
  have m := sub.reverse
  rw [List.reverse_reverse] at m
  have upper := d ys.reverse m (by rwa [List.length_reverse])
  rwa [along_reverse] at upper

theorem chain_rev (p : Trail x y es) : chain y (backwards es) = (chain x es).reverse := by
  induction p with
  | nil => rfl
  | @cons v x y es p ih =>
    change y :: (backwards ((x,v)::es)).map Prod.snd = (x :: chain v es).reverse
    simp only [backwards,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,Prod.swap,
      chain] at ih ⊢
    exact congrArg (· ++ [x]) ih

theorem chain_left (x : V) (es ds : List (V × V)) : (chain x es).Sublist (chain x (es++ds)) := by
  rw [chain,chain,List.map_append]
  exact List.Sublist.cons₂ _ (List.sublist_append_left _ _)

theorem chain_right (p : Trail x y es) (ds : List (V × V)) :
    (chain y ds).Sublist (chain x (es++ds)) := by
  induction p with
  | nil => exact List.Sublist.refl _
  | cons _ ih => exact ih.cons _

end Orienteering.Discount.Carve
