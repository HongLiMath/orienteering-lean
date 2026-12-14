import Orienteering.PrefixTable

namespace Orienteering.Prefix
open Grid Strip
variable {V : Type} {a u v x y : V} {I : Instance V} {R : Rat} {A xs vs : List V}
    {q : Row V} {ps : List (Row V)} {k : Nat}

structure Valid (x : V) (A : List V) (k : Nat) (q : Row V) : Prop where
  endpoints : Ends x q.last q.visits
  eligible : q.visits ⊆ A
  count : q.visits.length ≤ k+1

theorem Valid.extend (I : Instance V) (a : V) (p : Valid x A k q) (m : v ∈ A) :
    Valid x A (k+1) (advance I a q v) := by
  obtain ⟨ys,h⟩ := p.endpoints.1
  refine ⟨⟨?_,⟨_,rfl⟩⟩,?_,?_⟩
  · exact ⟨ys++[v],by rw [advance,h]; rfl⟩
  · intro z t
    rcases List.mem_append.mp t with old | last
    · exact p.eligible old
    · rw [List.mem_singleton.mp last]; exact m
  · have := p.count
    simp only [advance,List.length_append,List.length_cons,List.length_nil]
    omega

variable [DecidableEq V]

theorem valid (first : x ∈ A) (m : q ∈ table I a R A x k) : Valid x A k q := by
  induction k generalizing q with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨⟨⟨[],rfl⟩,⟨[],rfl⟩⟩,fun z h => by rw [List.mem_singleton.mp h]; exact first,
      Nat.le_refl _⟩
  | succ k ih =>
    rcases List.mem_append.mp (next_sub I m).1 with same | more
    · obtain ⟨e,r,c⟩ := ih same
      exact ⟨e,r,Nat.le_succ_of_le c⟩
    · obtain ⟨p,h,add⟩ := List.mem_flatMap.mp more
      obtain ⟨z,zmem,rfl⟩ := List.mem_map.mp add
      exact (ih h).extend I a zmem

structure Represents (I : Instance V) [DecidableEq V] (a : V) (R : Rat) (y : V) (vs : List V)
    (k : Nat) (q : Row V) : Prop where
  last : q.last = y
  high : Highest I a q.top vs
  same : Agree I a R q.top q.visits vs
  reward : value I vs ≤ value I q.visits
  price : along I.d q.visits ≤ along I.d vs + (k : Rat)*quantum I R

theorem Represents.extend (p : Represents I a R y vs k q) (pos : 0 ≤ R)
    (endsQ : ends q.last q.visits) (endsV : ends y vs)
    (lim : Limited I a R (vs++[v])) :
    Represents I a R v (vs++[v]) k (advance I a q v) := by
  refine ⟨rfl,p.high.more v,p.same.more v,?_,?_⟩
  · exact value_more I (p.same v (next_visible pos lim p.high)).symm p.reward
  · have le := p.price
    obtain ⟨xs,eq⟩ := endsQ
    obtain ⟨ys,rfl⟩ := endsV
    simp only [advance,eq,p.last,along_join,along] at le ⊢
    grind

theorem Represents.keep (p : Represents I a R y vs k q) (pos : 0 ≤ R)
    (m : q ∈ expand I a A ps) (le : k ≤ size I)
    (lim : Limited I a R vs) (sm : Small I a R vs) (nd : vs.Nodup) :
    ∃ r ∈ next I a R A ps, Represents I a R y vs (k+1) r := by
  have fits := p.same.fits_of pos lim p.high
  have cap := Rat.le_trans p.price (enough I pos lim sm nd le)
  obtain ⟨r,rm,l,h,agree,gain,cost⟩ := Prefix.keep I pos m fits cap
  refine ⟨r,rm,l.trans p.last,?_,?_,Rat.le_trans p.reward gain,?_⟩
  · rw [h]; exact p.high
  · rw [h]
    exact fun z hz => (agree z hz).trans (p.same z hz)
  · rw [Rat.natCast_add,Rat.add_mul]
    have := p.price
    grind

theorem represents (pos : 0 ≤ R) (k : Nat) (room : k ≤ size I) (count : vs.length ≤ k+1)
    (e : Ends x y vs) (nd : vs.Nodup) (avail : vs ⊆ A)
    (lim : Limited I a R vs) (sm : Small I a R vs) :
    ∃ q ∈ table I a R A x k, Represents I a R y vs k q := by
  induction k generalizing vs y with
  | zero =>
    obtain ⟨⟨s,rfl⟩,last⟩ := e
    have h : s = [] := by simpa using count
    subst s
    have eq := end_single last
    subst y
    refine ⟨_,.head _,rfl,⟨.head _,?_⟩,fun _ _ => Iff.rfl,Rat.le_refl,?_⟩
    · intro v m; obtain rfl := List.mem_singleton.mp m; exact Rat.le_refl
    · simp only [start,along]; grind
  | succ k ih =>
    have le : k ≤ size I := by omega
    by_cases short : vs.length ≤ k+1
    · obtain ⟨q,qm,p⟩ := ih le short e nd avail lim sm
      exact p.keep pos (List.mem_append.mpr (.inl qm)) le lim sm nd
    obtain ⟨zs,eq⟩ := e.2
    subst vs
    simp only [List.length_append,List.length_cons,List.length_nil] at short count
    have nz : zs ≠ [] := by intro h; rw [h,List.length_nil] at short; omega
    obtain ⟨ys,u,endZ⟩ := snoc nz
    have ez : Ends x u zs := ⟨first_left nz e.1,⟨ys,endZ⟩⟩
    have sub : zs ⊆ A := fun _ h => avail (List.mem_append.mpr (.inl h))
    have last : y ∈ A := avail (List.mem_append.mpr (.inr (.head _)))
    obtain ⟨q,qm,p⟩ := ih le (by omega) ez (List.nodup_append.mp nd).1 sub
      (limit_left lim) (small_left sm)
    have endq := (valid (sub (endpoints ez).1) qm).endpoints.2
    have step := p.extend pos endq ez.2 lim
    exact step.keep pos (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨q,qm,List.mem_map.mpr ⟨y,last,rfl⟩⟩))) le lim sm nd

end Orienteering.Prefix
