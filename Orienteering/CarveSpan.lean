import Orienteering.CarveCount
import Orienteering.ExtractTrail

namespace Orienteering.Discount.Carve

open DP
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


def edge (a : Trip V) := (a.src,a.dst)

def Joins (ts : List (Trip V)) (e : V × V) :=
  (∃ t ∈ ts, t.src = e.1) ∧ (∃ t ∈ ts, t.dst = e.2)

theorem Joins.mono {e : V × V} (m : Joins us e) (sub : us ⊆ ts) : Joins ts e := by
  obtain ⟨⟨p,mp,u⟩,q,mq,v⟩ := m
  exact ⟨⟨_,sub mp,u⟩,_,sub mq,v⟩

theorem tail_trail (p : Trail x y ((a::ts).map edge)) :
    x = a.src ∧ Trail a.dst y (ts.map edge) := by
  rw [List.map_cons,edge] at p
  cases p with
  | cons w => exact ⟨rfl,w⟩

/-- Stop just after the final departure from c.  Taking this whole
span ensures that later changes never split a previously chosen step. -/
theorem last_visit (p : Trail x y (ts.map edge)) (vis : ∃ t ∈ ts, t.src ∈ c) :
    ∃ b ∈ ts, b.src ∈ c ∧ ∃ us : List (Trip V), us.Sublist ts ∧ us.length < ts.length ∧
      Trail b.dst y (us.map edge) ∧ ∀ t ∈ us, t.src ∉ c := by
  induction ts generalizing x with
  | nil => simp at vis
  | cons a ts ih =>
    obtain ⟨_,tail⟩ := tail_trail p
    by_cases more : ∃ t ∈ ts, t.src ∈ c
    · obtain ⟨b,mb,hb,us,sub,len,u,no⟩ := ih tail more
      exact ⟨b,.tail _ mb,hb,us,sub.cons _,by rw [List.length_cons]; omega,u,no⟩
    obtain ⟨b,mb,hb⟩ := vis
    rcases List.mem_cons.mp mb with eq|m
    · subst b
      exact ⟨a,.head _,hb,ts,(List.Sublist.refl _).cons _,Nat.lt_succ_self _,tail,
        fun t mt ht => more ⟨t,mt,ht⟩⟩
    exact False.elim (more ⟨b,m,hb⟩)

variable [DecidableEq V]

def Skips (ts : List (Trip V)) (cs : List (List V)) :=
  ∀ t ∈ ts, ∀ c ∈ cs, t.src ∉ c

structure Trimmed (ts : List (Trip V)) (x y : V) (bs : List (List V))
    (I : Instance V) (fee : Rat) (us : List (Trip V)) (es : List (V × V)) : Prop where
  sub : us.Sublist ts
  avoids : Skips us bs
  net : ∀ v, total (divergence v) (us.map edge ++ es) = divergence v (x,y)
  size : us.length + es.length ≤ ts.length
  count : es.length ≤ bs.length
  links : ∀ e ∈ es, Joins ts e ∧ metric I e ≤ fee

theorem sum_net (v x y z : V) :
    divergence v (x,y) + divergence v (y,z) = divergence v (x,z) := by
  unfold divergence; dsimp only; grind

end Orienteering.Discount.Carve
