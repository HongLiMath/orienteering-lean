import Orienteering.CarveSpan

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


variable [DecidableEq V] {fee : Rat}

theorem Trimmed.keep (p : Trimmed ts a.dst y bs I fee us es) (ok : ∀ c ∈ bs, a.src ∉ c) :
    Trimmed (a::ts) a.src y bs I fee (a::us) es := by
  refine ⟨p.sub.cons₂ _,?_,?_,?_,p.count,?_⟩
  · intro t m
    rcases List.mem_cons.mp m with e|mt
    · exact e ▸ ok
    exact p.avoids t mt
  · intro v
    rw [List.map_cons,List.cons_append,total,p.net]
    exact sum_net _ _ _ _
  · have := p.size
    rw [List.length_cons,List.length_cons]; omega
  exact fun e me => ⟨(p.links e me).1.mono (fun _ h => .tail _ h),
    (p.links e me).2⟩

theorem Trimmed.jump {vs : List (Trip V)}
    (p : Trimmed vs b.dst y (bs.erase c) I fee us es)
    (mc : c ∈ bs) (m : b ∈ a::ts) (sub : vs.Sublist (a::ts)) (len : vs.length < (a::ts).length)
    (no : ∀ t ∈ vs, t.src ∉ c) (le : I.d a.src b.dst ≤ fee) :
    Trimmed (a::ts) a.src y bs I fee us ((a.src,b.dst)::es) := by
  refine ⟨p.sub.trans sub,?_,?_,?_,?_,?_⟩
  · intro t mt d md
    by_cases eq : d = c
    · subst d
      exact no _ (p.sub.subset mt)
    exact p.avoids _ mt _ ((List.mem_erase_of_ne eq).mpr md)
  · intro v
    have h := p.net v
    rw [total_append] at h
    rw [total_append,total,← sum_net v a.src b.dst y,← h]
    grind
  · have := p.size
    rw [List.length_cons]; omega
  · have := p.count
    rw [List.length_erase_of_mem mc] at this
    have := List.length_pos_of_mem mc
    rw [List.length_cons]; omega
  intro e me
  rcases List.mem_cons.mp me with eq|tail
  · subst e
    exact ⟨⟨⟨a,.head _,rfl⟩,b,m,rfl⟩,le⟩
  exact ⟨(p.links _ tail).1.mono sub.subset,(p.links _ tail).2⟩

theorem trim_one (diam : ∀ c ∈ bs, Narrow I r c) (p : Trail x y (ts.map edge))
    (short : ∀ t ∈ ts, I.d t.src t.dst ≤ 2*g) :
    ∃ us es, Trimmed ts x y bs I (2*r+2*g) us es := by
  suffices aux : ∀ n, ts.length ≤ n → ∃ us es, Trimmed ts x y bs I (2*r+2*g) us es from
    aux ts.length (Nat.le_refl _)
  intro fuel
  induction fuel generalizing ts x bs with
  | zero =>
    intro len
    have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ts
    simp only [List.map_nil] at p
    cases p
    exact ⟨[],[],.slnil,by simp [Skips],by intro v; simp only [List.map_nil,List.nil_append,divergence,total]; grind,
      Nat.le_refl _,Nat.zero_le _,by simp⟩
  | succ n ih =>
    intro len
    cases ts with
    | nil =>
      simp only [List.map_nil] at p
      cases p
      exact ⟨[],[],.slnil,by simp [Skips],by intro v; simp only [List.map_nil,List.nil_append,divergence,total]; grind,
        Nat.le_refl _,Nat.zero_le _,by simp⟩
    | cons a ts =>
      obtain ⟨rfl,tail⟩ := tail_trail p
      by_cases hit : ∃ c ∈ bs, a.src ∈ c
      · obtain ⟨c,mc,ma⟩ := hit
        obtain ⟨b,mb,inC,vs,sub,lt,rest,no⟩ := last_visit p ⟨a,.head _,ma⟩
        obtain ⟨us,es,good⟩ := ih (bs := bs.erase c)
          (fun d md => diam d (List.mem_of_mem_erase md)) rest
          (fun _ m => short _ (sub.subset m)) (by omega)
        have price : I.d a.src b.dst ≤ 2*r+2*g := by
          have := diam c mc _ ma _ inC
          have := short b mb
          have := I.triangle a.src b.src b.dst
          grind
        exact ⟨_,_,good.jump mc mb sub lt no price⟩
      obtain ⟨us,es,good⟩ := ih diam tail (fun _ m => short _ (.tail _ m))
        (by rw [List.length_cons] at len; omega)
      exact ⟨_,_,good.keep (fun c mc ma => hit ⟨c,mc,ma⟩)⟩

end Orienteering.Discount.Carve
