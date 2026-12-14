import Orienteering.SiblingScore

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


/-- Candidate vertex lists are obtained from the block masks. -/
def inBlock (I : Instance V) (p : V → Bool) := I.vertices.filter p

omit [DecidableEq V] in
theorem inBlock_eq (I : Instance V) (p : V → Bool) :
    members (inBlock I p) = accepts p := by
  funext v; simp [inBlock,members,accepts,I.complete]

theorem listed_block (h : History I A l fs s) (d : Block fs s C) :
    ∃ p ∈ blockList I fs s, members (inBlock I p) = C := by
  obtain ⟨p,m,rfl⟩ := ((blockList_ok h).1 C).mp d
  exact ⟨p,m,inBlock_eq ..⟩

namespace Side

def parents (I : Instance V) (fs : List (Frame V)) (s : State V) (x y : V) :=
  (blockList I fs s).filter fun p => p x && p y

def branches (I : Instance V) (fs : List (Frame V)) (s : State V) (x y : V) :=
  (blockList I fs s).filter fun p => !p x && !p y

def expansions (I : Instance V) (fs : List (Frame V)) (s : State V)
    (a x y : V) (i j : Nat) :=
  (parents I fs s x y).flatMap fun c =>
    (branches I fs s x y).flatMap fun p => removeAll I fs s (inBlock I c) a x y i j [p]

theorem expand (u : Side I A l μ fee ε n fs s us H X B [])
    (fixed : A x = true) (finish : A y = true) (zs : List V) (eqX : X = vertices x y zs)
    (incl : ∀ z, A z = true → X z)
    (cut : Truncation (Block fs s) X (members xs))
    (d : Block fs s (members ys)) (holds : Prune.Sub X (members ys))
    (within : Prune.Sub (members ys) B)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : expansions I fs s a x y i j ⊆ slot.menu) :
    Bridge slot (4*μ) (price I us fs x y zs fee ε n)
      (ordinaryScore I fs s xs) (ordinaryScore I fs s ys) := by
  let H' := Block fs s
  let P := fun C => ∀ ys, members ys = C → H' C → Prune.Sub X C → Prune.Sub C B →
    Bridge slot (4*μ) (price I us fs x y zs fee ε n)
      (ordinaryScore I fs s xs) (ordinaryScore I fs s ys)
  have mx := incl _ fixed
  have my := incl _ finish
  have baseCase (C) (sub : Prune.Sub C (members xs)) : P C := by
    intro ys same c keep _
    have eq : members xs = C :=
      funext fun _ => propext ⟨fun t => cut.least _ c keep t,fun t => sub t⟩
    rw [score_eq u.hist fixed (cut.sub mx) cut.block (eq.trans same.symm)]
    exact .stop _
  have step (C D K) (sib : Sibling H' C D K) (h : Prune.Sub X D) (prev : P D) : P C := by
    intro ws same c keep sub
    obtain ⟨p,pm,rfl⟩ := ((blockList_ok u.hist).1 K).mp sib.extra
    obtain ⟨r,rm,eq⟩ := listed_block u.hist c
    obtain ⟨b,bm,beq⟩ := listed_block u.hist sib.old
    have pm' : p ∈ branches I fs s x y := by
      have hx := sib.dis (h mx)
      have hy := sib.dis (h my)
      exact List.mem_filter.mpr ⟨pm,by simp [accepts] at hx hy; simp [hx,hy]⟩
    have rm' : r ∈ parents I fs s x y := by
      rw [inBlock_eq] at eq
      exact List.mem_filter.mpr ⟨rm,(Bool.and_eq_true _ _).mpr
        ⟨show accepts r x from eq.symm ▸ keep mx,show accepts r y from eq.symm ▸ keep my⟩⟩
    rw [score_eq u.hist fixed (show members ws x from same.symm ▸ keep mx)
      (same.symm ▸ c) (same.trans eq.symm)]
    refine (prev _ beq sib.old h (fun _ v => sub (sib.left v))).append ?_
    refine u.add_branch (a := a) (i := i) (j := j) (p := p) fixed finish zs eqX incl
      (by rw [beq]; exact h) (by rw [eq]; exact sub) (by rw [beq,eq]; exact sib)
      slot target base ?_
    intro e me
    exact items (List.mem_flatMap.mpr ⟨r,rm',List.mem_flatMap.mpr ⟨p,pm',me⟩⟩)
  have go (D : Region V) (binary : Binary H' D) : P D := by
    induction binary with
    | tip single =>
      intro ws same c sub w
      exact baseCase _ (fun v t => by rw [← single x v (sub mx) t]; exact cut.sub mx) ws same c sub w
    | @fork C D K hd hk dis union _ _ ih jh =>
      intro ws same c sub w
      by_cases left : Prune.Sub X D
      · exact step C D K ⟨c,hd,hk,dis,union⟩ left ih ws same c sub w
      by_cases right : Prune.Sub X K
      · exact step C K D ⟨c,hk,hd,fun _ k d => dis d k,fun v => (union v).trans or_comm⟩
          right jh ws same c sub w
      have meet (J : Region V) (no : ¬ Prune.Sub X J) : ∃ v, X v ∧ ¬ J v :=
        Classical.byContradiction fun none => no fun v xv =>
          Classical.byContradiction fun nv => none ⟨v,xv,nv⟩
      obtain ⟨vk,xk,nk⟩ := meet K right
      obtain ⟨vd,xd,nd⟩ := meet D left
      have covers (J : Region V) (j : H' J) (no : ¬ Prune.Sub X J) (hit : ∃ v, X v ∧ J v) (v : V) (ju : J v) :
          members xs v := by
        rcases u.hist.nested cut.block j with bad | ok | away
        · exact (no (fun _ t => bad (cut.sub t))).elim
        · exact ok ju
        obtain ⟨v,xv,jv⟩ := hit
        exact (away (cut.sub xv) jv).elim
      exact baseCase _ (fun v cv => ((union v).mp cv).elim
        (covers D hd left ⟨vk,xk,((union _).mp (sub xk)).resolve_right nk⟩ v) (covers K hk right ⟨vd,xd,((union _).mp (sub xd)).resolve_left nd⟩ v)) ws same c sub w
  exact go _ (u.hist.binary d) ys rfl d holds within

end Side

end

end Orienteering.Growth.Param
