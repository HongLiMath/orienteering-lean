import Orienteering.CarveTrim

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


variable [DecidableEq V]

structure Clipped (ts : List (Trip V)) (m : Nat) (bs : List (List V))
    (I : Instance V) (fee : Rat) (us : List (Trip V)) (es : List (V × V)) : Prop where
  sub : us.Sublist ts
  avoids : Skips us bs
  net : ∀ v, total (divergence v) (us.map edge ++ es) = total (divergence v) (ts.map edge)
  size : us.length + es.length ≤ ts.length
  count : es.length ≤ m*bs.length
  links : ∀ e ∈ es, Joins ts e ∧ metric I e ≤ fee

theorem clip_many (diam : ∀ c ∈ bs, Narrow I r c)
    (paths : ∀ ts ∈ pieces, ∃ x y, Trail x y (ts.map edge))
    (short : ∀ t ∈ pieces.flatten, I.d t.src t.dst ≤ 2*g) :
    ∃ us es, Clipped pieces.flatten pieces.length bs I (2*r+2*g) us es := by
  induction pieces with
  | nil =>
    exact ⟨[],[],.slnil,by simp [Skips],fun _ => rfl,Nat.le_refl _,Nat.zero_le _,by simp⟩
  | cons ts rest ih =>
    rw [List.flatten_cons] at short ⊢
    obtain ⟨x,y,path⟩ := paths ts (.head _)
    obtain ⟨us,es,head⟩ := trim_one diam path
      (fun t m => short t (List.mem_append.mpr (.inl m)))
    obtain ⟨vs,ds,tail⟩ := ih (fun t m => paths t (.tail _ m))
      (fun t m => short t (List.mem_append.mpr (.inr m)))
    refine ⟨us++vs,es++ds,head.sub.append tail.sub,?_,?_,?_,?_,?_⟩
    · intro t m
      rcases List.mem_append.mp m with l|u
      · exact head.avoids _ l
      exact tail.avoids _ u
    · intro v
      have hh := head.net v
      have tt := tail.net v
      rw [total_append] at hh tt
      simp only [List.map_append,total_append,path.net]
      grind
    · have := head.size
      have := tail.size
      simp only [List.length_append]
      omega
    · have := head.count
      have := tail.count
      rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    intro e me
    rcases List.mem_append.mp me with l|u
    · exact ⟨(head.links e l).1.mono (List.subset_append_left _ _),(head.links e l).2⟩
    exact ⟨(tail.links e u).1.mono (List.subset_append_right _ _),(tail.links e u).2⟩

def kept (cs : List (List V)) (t : Trip V) := decide (t.src ∈ cs.flatten)

def dropSteps (cs : List (List V)) (us : List (Trip V)) :=
  us.filter fun t => !kept cs t

theorem drop_length (cs : List (List V)) (us : List (Trip V)) :
    (dropSteps cs us).length = ((us.map Trip.src).filter (missed cs)).length := by
  rw [List.filter_map,List.length_map]
  unfold dropSteps
  congr 2
  funext t
  unfold missed kept
  dsimp only [Function.comp_apply]
  grind

theorem sum_steps (f : V × V → Rat) (ts : List (Trip V)) (cs : List (List V)) :
    total f ((ts.filter (kept cs)).map edge) + total f ((dropSteps cs ts).map edge) =
      total f (ts.map edge) := by
  induction ts with
  | nil => simp [total,dropSteps,Rat.zero_add]
  | cons t ts ih =>
    unfold dropSteps at *
    rw [List.filter_cons,List.filter_cons,List.map_cons,total]
    cases eq : kept cs t <;> simp only [Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,List.map_cons,total] <;> grind

end Orienteering.Discount.Carve
