import Orienteering.ClosedPair

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

omit [DecidableEq V]

variable {r : Trip V} {w : V} {k δ : Rat}


variable {U L : Type} {xs : List U}

theorem repeat_label (label : U → L) (bad : ¬(xs.map label).Nodup) :
    ∃ a b ys, xs.Perm (a :: b :: ys) ∧ label a = label b := by
  classical
  induction xs with
  | nil => exact False.elim (bad .nil)
  | cons u xs ih =>
    rw [List.map_cons,List.nodup_cons] at bad
    by_cases again : label u ∈ xs.map label
    · obtain ⟨v,m,e⟩ := List.mem_map.mp again
      exact ⟨u,v,_,(List.perm_cons_erase m).cons _,e.symm⟩
    obtain ⟨a,b,ys,p,eq⟩ := ih (fun k => bad ⟨again,k⟩)
    have lift : (u :: a :: b :: ys).Perm (a :: b :: u :: ys) :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    exact ⟨a,b,_,(p.cons u).trans lift,eq⟩

def ends (p : U × U) := [p.1,p.2]

theorem pair_labels (label : U → L) (ls : List L)
    (all : ∀ x ∈ xs, label x ∈ ls) (count : ls.length + 2*n ≤ xs.length) :
    ∃ (pairs : List (U × U)) (tail : List U), pairs.length = n ∧ xs.Perm (pairs.flatMap ends ++ tail) ∧
      ∀ p ∈ pairs, label p.1 = label p.2 := by
  classical
  induction n generalizing xs with
  | zero => exact ⟨[],xs,rfl,.refl _,by simp⟩
  | succ n ih =>
    have bad : ¬ (xs.map label).Nodup := by
      intro nd
      have sub : xs.map label ⊆ ls := by
        intro l m
        obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
        exact all _ k
      have := nodup_length nd sub
      rw [List.length_map] at this
      omega
    obtain ⟨a,b,ys,p,eq⟩ := repeat_label label bad
    have size := p.length_eq
    simp only [List.length_cons] at size
    have avail : ∀ u ∈ ys, label u ∈ ls :=
      fun u m => all u (p.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
    obtain ⟨pairs,tail,len,pm,h⟩ := ih avail (by omega)
    exact ⟨(a,b)::pairs,tail,by simp [len],p.trans ((pm.cons _).cons _),
      List.forall_mem_cons.mpr ⟨eq,h⟩⟩

def labels (xs : List V) := xs.flatMap fun x => xs.map fun y => (x,y)

theorem label_mem {a b : V} {xs : List V} (ha : a ∈ xs) (hb : b ∈ xs) : (a,b) ∈ labels xs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩

theorem labels_size (xs : List V) : (labels xs).length = xs.length * xs.length := by
  have aux (ys : List V) : (ys.flatMap fun x => xs.map fun y => (x,y)).length =
      ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact aux xs


end Reserve

end Orienteering.Discount
