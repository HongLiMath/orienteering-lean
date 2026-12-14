import Orienteering.CommonFinal

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}


def phase (I : Instance V) (es : Pairs V) := scan I (empty V) es

def Layer (I : Instance V) (es : Pairs V) (D : Region V) :=
  ∃ ds, ds <+: es ∧ ∃ z, D = (phase I ds).part z

theorem layer_sub (p : ds <+: es) (h : Layer I ds D) : Layer I es D := by
  obtain ⟨cs,p',w⟩ := h
  exact ⟨cs,p'.trans p,w⟩

theorem layer_nested (d : Layer I es D) (b : Layer I es B) :
    Prune.Sub D B ∨ Prune.Sub B D ∨ Away D B := by
  obtain ⟨ds,p,u,rfl⟩ := d
  obtain ⟨cs,t,v,rfl⟩ := b
  by_cases hit : ∃ z, (phase I ds).part u z ∧ (phase I cs).part v z
  · obtain ⟨z,(zu : (phase I ds).name z = _),(zv : (phase I cs).name z = _)⟩ := hit
    rcases List.prefix_or_prefix_of_prefix p t with ⟨ts,rfl⟩ | ⟨ts,rfl⟩
    · left
      intro i hi
      simp only [phase,part,scan_append] at *
      exact (scan_unites I ts (hi.trans zu.symm)).trans zv
    right; left
    intro i hi
    simp only [phase,part,scan_append] at *
    exact (scan_unites I ts (hi.trans zv.symm)).trans zu
  exact .inr (.inr (fun z d b => hit ⟨z,d,b⟩))

theorem layer_binary (d : Layer I es D) : Binary (Layer I es) D := by
  obtain ⟨ds,p,z,rfl⟩ := d
  generalize eq : ds.reverse = bs
  have revEq : ds = bs.reverse := by rw [← eq,List.reverse_reverse]
  clear eq
  subst ds
  induction bs generalizing z with
  | nil => exact .tip (fun _ _ a b => Eq.trans a (Eq.symm b))
  | cons e bs ih =>
    obtain ⟨u,v⟩ := e
    rw [List.reverse_cons] at p ⊢
    have prev := (List.prefix_append _ _).trans p
    let w := phase I bs.reverse
    rw [show phase I (bs.reverse ++ [(u,v)]) = add I w u v by
      unfold phase; rw [scan_append]; rfl]
    by_cases ne : w.name u = w.name v
    · rw [add,if_pos ne]; exact ih z prev
    by_cases hit : w.name z = w.name u ∨ w.name z = w.name v
    · exact .fork (A := w.part u) (B := w.part v)
        ⟨_,prev,u,rfl⟩ ⟨_,prev,v,rfl⟩ (fun _ a b => ne (Eq.trans (Eq.symm a) b))
        (fun t => by simp only [part,same]; grind) (ih u prev) (ih v prev)
    have eq : (add I w u v).part z = w.part z := by
      funext a
      simp only [part,same]
      grind
    rw [eq]
    exact ih z prev

theorem layer_connected (sub : es ⊆ w.links) (d : Layer I es D) :
    Connected w.graph full D := by
  obtain ⟨ds,p,z,rfl⟩ := d
  apply connected_more (((valid_empty V).scan I ds).connected z)
  intro i j e
  rcases origins e with e | a | a
  · simp [empty,graph] at e
  · exact .inl (sub (p.subset a))
  exact .inr (sub (p.subset a))

def layerList (I : Instance V) (es : Pairs V) :=
  (List.range (es.length+1)).flatMap fun k =>
    let t := phase I (es.take k)
    I.vertices.map fun v z => decide (t.name z = t.name v)

theorem layer_spec (I : Instance V) (es : Pairs V) :
    Represents (Layer I es) (layerList I es) := by
  intro D
  simp only [Layer,layerList,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨ds,p,u,rfl⟩
    exact ⟨_,⟨ds.length,Nat.lt_succ_of_le p.length_le,u,I.complete _,rfl⟩,by
      rw [← List.prefix_iff_eq_take.mp p]
      funext z; simp [accepts,part]⟩
  rintro ⟨_,⟨k,_,u,_,rfl⟩,rfl⟩
  exact ⟨_,List.take_prefix k es,u,by funext z; simp [accepts,part]⟩

theorem layer_size (I : Instance V) (es : Pairs V) :
    (layerList I es).length ≤ (es.length+1)*I.vertices.length := by
  unfold layerList
  simpa only [List.length_range] using many_bound (List.range (es.length+1))
    (fun k => I.vertices.map fun v z => decide
      ((phase I (es.take k)).name z = (phase I (es.take k)).name v))
    (n := I.vertices.length) (by simp)

end Wood

end Orienteering.Growth.Param
