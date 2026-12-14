import Orienteering.LayerRules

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


/-- Split an inactive cell into its maximal common subblocks.
This partition is used only to integrate the degree bound. -/
def MaxIn (H : Region V → Prop) (B D : Region V) :=
  H D ∧ Prune.Sub D B ∧ ∀ C, H C → Prune.Sub C B → Prune.Sub D C → Prune.Sub C D

def IdlePart (H : Region V → Prop) (b : State V) (F D : Region V) :=
  hits F D ∧ ∃ B ∈ groups b F false, MaxIn H B D

section
omit [DecidableEq V]

theorem distinct_copy (cs : Cells V) :
    ∃ ds : Cells V, ds.Nodup ∧ ∀ D, D ∈ ds ↔ D ∈ cs := by
  induction cs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons C cs ih =>
    obtain ⟨ds,nd,eq⟩ := ih
    by_cases has : C ∈ ds
    · exact ⟨ds,nd,fun D => by rw [List.mem_cons,← eq]; grind⟩
    exact ⟨C::ds,List.nodup_cons.mpr ⟨has,nd⟩,by simp [eq]⟩

end

theorem split_list {bs : List (V → Bool)} (list : Represents H bs)
    (b : State V) (F : Region V) :
    ∃ ds : Cells V, ds.Nodup ∧ ∀ D, D ∈ ds ↔ IdlePart H b F D := by
  obtain ⟨ds,nd,eq⟩ := distinct_copy ((bs.map accepts).filter fun D => decide (IdlePart H b F D))
  refine ⟨ds,nd,fun D => ?_⟩
  rw [eq,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  revert p
  rintro ⟨_,C,_,c,_,_⟩
  obtain ⟨p,m,rfl⟩ := (list _).mp c
  exact List.mem_map.mpr ⟨p,m,rfl⟩

section
omit [DecidableEq V]

theorem max_unique (h : ∀ C, H C → T.block C)
    (a : MaxIn H X B) (d : MaxIn H X D) (bv : B v) (dv : D v) : B = D := by
  have eq : Prune.Sub B D ∧ Prune.Sub D B := by
    rcases T.nested (h _ a.1) (h _ d.1) with le | ge | dis
    · exact ⟨le,a.2.2 _ d.1 d.2.1 le⟩
    · exact ⟨d.2.2 _ a.1 a.2.1 ge,ge⟩
    exact (dis bv dv).elim
  exact funext fun _ => propext ⟨fun x => eq.1 x,fun x => eq.2 x⟩

end

def SharedActive (H : Region V → Prop) (b : State V) (F : Region V) :=
  ∀ D ∈ groups b F true, H D

structure Split (H : Region V → Prop) (b : State V) (F : Region V) (idle : Cells V) : Prop where
  active : SharedActive H b F
  cold : ∀ D, D ∈ idle ↔ IdlePart H b F D
  distinct : (groups b F true ++ idle).Nodup
  apart : Apart (groups b F true ++ idle)
  shared : ∀ D ∈ groups b F true ++ idle, H D
  covers : ∀ v, F v → ∃ D ∈ groups b F true ++ idle, D v

theorem split_exists (a : Sound I A b) (hist : History I A l fs s)
    (other : History I A r gs q) (eq : H = joint fs s gs q)
    (good : SharedActive H b F) : ∃ idle, Split H b F idle := by
  subst H
  let H := joint fs s gs q
  obtain ⟨idle,nd,cold⟩ := split_list (commonList_ok hist other) b F
  have old := partition_apart b F
  obtain ⟨na,_,sep⟩ := List.nodup_append.mp (partition_nodup (F := F) a)
  have dis (D B : Region V) (d : D ∈ groups b F true) (e : B ∈ idle) : Away D B := by
    obtain ⟨_,C,c,_,sub,_⟩ := (cold _).mp e
    exact fun _ x y => old (List.mem_append.mpr (.inl d)) (List.mem_append.mpr (.inr c))
      (sep D d C c) x (sub y)
  refine ⟨idle,good,cold,List.nodup_append.mpr ⟨na,nd,?_⟩,?_,?_,?_⟩
  · intro D d B e eq
    obtain ⟨⟨v,_,bv⟩,_⟩ := (cold _).mp e
    exact dis D B d e (eq.symm ▸ bv) bv
  · intro B D m n ne v bv dv
    rcases List.mem_append.mp m with mb | mb <;> rcases List.mem_append.mp n with md | md
    · exact old (List.mem_append.mpr (.inl mb)) (List.mem_append.mpr (.inl md)) ne bv dv
    · exact dis B D mb md bv dv
    · exact dis D B md mb dv bv
    obtain ⟨_,C,c,h⟩ := (cold _).mp mb
    obtain ⟨_,E,e,k⟩ := (cold _).mp md
    have same : C = E := by
      apply Classical.byContradiction
      exact fun t => old (List.mem_append.mpr (.inr c)) (List.mem_append.mpr (.inr e))
        t (h.2.1 bv) (k.2.1 dv)
    subst E
    exact ne (max_unique (T := hist.hierarchy) (fun _ t => t.1) h k bv dv)
  · intro D m
    rcases List.mem_append.mp m with d | d
    · exact good D d
    obtain ⟨_,_,_,p⟩ := (cold _).mp d
    exact p.1
  · intro v fv
    rcases List.mem_append.mp (covers a fv) with m | m
    · exact ⟨_,List.mem_append.mpr (.inl m),rfl⟩
    have oneV : H (one v) := ⟨singleton_block hist v,singleton_block other v⟩
    obtain ⟨D,d,dv,sub,maximal⟩ := largest_inside I oneV (show b.cell v v from rfl)
    exact ⟨D,List.mem_append.mpr (.inr ((cold _).mpr
      ⟨⟨v,fv,dv⟩,_,m,d,sub,maximal⟩)),dv⟩

end

end Orienteering.Growth.Param
