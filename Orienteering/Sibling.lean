import Orienteering.SideBridge

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)

variable {K L R : Region V} {b₀ : V → Bool}


/-- D is the child containing X and K is its sibling. -/
structure Sibling (H : Region V → Prop) (C D K : Region V) : Prop where
  parent : H C
  old : H D
  extra : H K
  dis : Away D K
  cover : ∀ v, C v ↔ D v ∨ K v

section
omit [DecidableEq V]

theorem Sibling.left (t : Sibling H C D K) : Prune.Sub D C :=
  fun _ d => (t.cover _).mpr (.inl d)

theorem Sibling.right (t : Sibling H C D K) : Prune.Sub K C :=
  fun _ d => (t.cover _).mpr (.inr d)

theorem Sibling.remove (t : Sibling H C D K) : rest C K = D := by
  funext v
  apply propext
  constructor
  · rintro ⟨cv,nv⟩
    exact ((t.cover _).mp cv).resolve_right nv
  exact fun d => ⟨t.left d,t.dis d⟩

theorem Sibling.ancestor (t : Sibling T.block C D K) (bv : K v)
    (r : T.block R) (rv : R v) (up : ¬ Prune.Sub R K) : Prune.Sub D R := by
  rcases T.nested t.parent r with cr | rc | away
  · exact fun _ d => cr (t.left d)
  · rcases T.nested t.old r with dr | rd | dis
    · exact dr
    · exact (t.dis (rd rv) bv).elim
    exact (up fun _ w => ((t.cover _).mp (rc w)).resolve_left (fun d => dis d w)).elim
  exact (away (t.right bv) rv).elim

theorem Sibling.leaf {E : Prune.Graph V} (t : Sibling H C D K)
    (tree : Forest E full) (con : ∀ R, H R → Connected E full R)
    (dx : D x) (kv : K v) : Leaf E C K := by
  obtain ⟨i,j,⟨_,_,ki,nj,edge⟩,ci,cj⟩ :=
    con _ t.parent K v x trivial (t.right kv) trivial (t.left dx) kv (t.dis dx)
  refine ⟨i,j,⟨ci,cj,ki,nj,edge⟩,?_⟩
  rintro a b ⟨_,cb,ka,nb,e⟩
  exact tree K D (fun _ k d => t.dis d k) (con _ t.extra) (con _ t.old)
    i j a b trivial trivial trivial trivial ki (((t.cover _).mp cj).resolve_right nj)
    ka (((t.cover _).mp cb).resolve_right nb) edge e

theorem block_point (b : Block fs s B) : ∃ x, B x := by
  rcases b with ⟨f,_,v,rfl⟩ | ⟨v,rfl⟩ <;> exact ⟨v,rfl⟩

end

namespace Side
theorem sibling (u : Side I A l μ fee ε n fs s us H X B [])
    (incl : ∀ z, A z = true → X z) (fixed : A x = true) (sub : Prune.Sub X D)
    (t : Sibling (Block fs s) C D (accepts p)) :
    Side I A l μ fee ε n fs s us H X B [p] := by
  have ok : ∀ ⦃J⦄, Masks fs [p] J → Block fs s J := by
    rintro J (old | ⟨w,m,rfl⟩)
    · exact u.hist.hierarchy.member old
    rw [List.eq_of_mem_singleton m]
    exact t.extra
  refine ⟨u.hist,u.paid,u.bound,u.cut,u.nonneg,u.loss,ok,?_,
    u.alloc.error,u.alloc.owner,u.alloc.cap,?_⟩
  · rintro J (old | ⟨w,m,rfl⟩) z perm
    · exact u.hist.safe perm old
    rw [List.eq_of_mem_singleton m]
    exact t.dis (sub (incl z perm))
  rintro J (old | ⟨w,m,rfl⟩)
  · exact u.alloc.rule (Or.inl old)
  rw [List.eq_of_mem_singleton m]
  right
  refine ⟨fun _ d xz => t.dis (sub xz) d,?_⟩
  intro z dz a ma no
  obtain ⟨r,rz⟩ := u.paid.valid z a ma
  have hitsD := Sibling.ancestor (T := u.hist.hierarchy) t dz r rz no
  exact ⟨x,incl x fixed,hitsD (sub (incl x fixed))⟩

end Side

end

end Orienteering.Growth.Param
