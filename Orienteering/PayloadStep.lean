import Orienteering.BandContactRecords

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

def size (n gaps paths links : Nat) := 2*(paths + links*(n+2) + 2*gaps)+1

def capAt (n gaps N h : Nat) :=
  size n gaps h (h+6*N+(h+6*N)+1)

theorem mono_size {i j p q : Nat} (n g : Nat)
    (a : i ≤ j) (b : p ≤ q) : size n g i p ≤ size n g j q :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add a (Nat.mul_le_mul_right _ b)) _)) _

omit [DecidableEq V] in
theorem replace_le (f : Wood V) (color : V → Bool) (x y : V) :
    (Wood.replace f color x y).links.length ≤ f.links.length+1 :=
  Nat.succ_le_succ (List.length_filter_le ..)

theorem insert_le (I : Instance V) (f w : Wood V) (x y : V) :
    (Wood.insert I f w x y).links.length ≤ f.links.length+1 := by
  unfold Wood.insert
  split
  · exact Nat.le_succ _
  split
  · exact Nat.le_succ _
  dsimp only
  split <;> apply replace_le

theorem exchange_le (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (x y : V) :
    (Wood.exchangePlan I f bs ps xs x y).1.links.length ≤ f.links.length+1 := by
  unfold Wood.exchangePlan Wood.orient
  split <;> apply replace_le

theorem step (mem : e ∈ Mix.oneStep I A b l r xs f w i j) :
    e.emit.length ≤ size b.n b.gaps.length b.H.length (f.links.length+1) := by
  unfold Mix.oneStep at mem
  split at mem
  · let ps := Mix.masks I A b.H l r
    let bs := Mix.levels I A l f
    let p := Wood.exchangePlan I f bs ps xs i j
    have bound := (Mix.entries_size I b p.1 (Wood.augmentedSet f ps xs i j)
      p.2).2 e (List.mem_of_mem_take mem)
    exact Nat.le_trans bound.2 (mono_size _ _ (Nat.le_refl _) (exchange_le ..))
  contradiction

end Orienteering.Growth.Completion.Payload
