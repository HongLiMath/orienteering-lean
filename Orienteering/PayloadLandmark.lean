import Orienteering.PayloadTask

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

open Discount.Landmark Landmarks
variable {task : Landmarks.Task V} {d : Settings V} {u v a t : V} {D B R : Rat}
  {c : Config} {q : Guess V} {w₁ w₂ : Landmark.Proposal V}

def landSize (p k N : Nat) := capAt 1 1 N (7 * allBound p k N)

theorem guessed_paths {js : List Job} {limit : Rat} (wp : 0 ≤ c.width) (has : q ∈ guesses I c.k)
    (mem : xs ∈ q.paths c I x y js limit η m) :
    xs.length ≤ landSize c.n c.k I.vertices.length := by
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
  have le := all (count_rows has wp x y) m
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [List.length_tail]
  exact Nat.le_trans (Nat.sub_le ..) le

theorem core_walks (wp : 0 ≤ c.width) (mem : xs ∈ c.walks I x y) :
    xs.length ≤ landSize c.n c.k I.vertices.length := by
  obtain ⟨q,has,h⟩ := List.mem_flatMap.mp mem
  exact guessed_paths wp has h

theorem extras {ps : List (Loops.Port V)} {p : Loops.Proposal V} (wp : 0 ≤ c.width)
    (mem : p ∈ c.fixedAt I a t R ps) : volume p ≤ landSize c.n c.k I.vertices.length := by
  obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp mi
  obtain ⟨y,_,my⟩ := List.mem_flatMap.mp mj
  obtain ⟨xs,h,rfl⟩ := List.mem_map.mp my
  let L := labels I a t ps
  let J := localRewards I a (L.vertex i) y R (L.past i) (L.past j)
  exact core_walks (I:=J) (x:=L.vertex i) (y:=y) (xs:=xs) wp h

theorem large {d z : Nat} (mem : e ∈ (networks I (settingFor z d) a t R).arcs) :
    e.emit.length ≤ landSize pairQuota (sampleQuota d) I.vertices.length +
      plainSize I.vertices.length + 2 := by
  unfold networks at mem
  split at mem
  · rename_i pos
    let c := settingFor z d R
    have wp : 0 ≤ c.width :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt pos)
    let ps := c.cutStates I a R
    let ps' := borders I a t ++ (withFields I a t R (withScale I R ps [] [])).extraPorts
    exact network (n:=landSize c.n c.k I.vertices.length) (ex:=c.fixedAt I a t R ps') (ps:=ps) (R:=R)
      (I:=I) (a:=a) (t:=t) (γ:=R) (fun p m => extras (I:=I) (a:=a) (t:=t) (R:=R) (ps:=ps') (p:=p) wp m) mem
  contradiction

end Orienteering.Growth.Completion.Payload
