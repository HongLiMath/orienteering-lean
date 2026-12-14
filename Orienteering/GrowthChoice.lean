import Orienteering.Growth

namespace Orienteering.Growth
variable {V : Type} {o : Offer V} {xs : List (Offer V)}

theorem first_none : first xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [first]
  | cons a t => rw [first]; split <;> simp

theorem first_min (h : first xs = some o) :
    o ∈ xs ∧ ∀ p ∈ xs, o.1 ≤ p.1 := by
  induction xs generalizing o with
  | nil => simp [first] at h
  | cons a xs ih =>
    rw [first] at h
    split at h
    · next e =>
        rw [first_none] at e
        simp only [Option.some.injEq] at h
        subst a
        simp [e,Rat.le_refl]
    · next b e =>
        obtain ⟨m,small⟩ := ih e
        simp only [Option.some.injEq] at h
        subst o
        split
        · next le =>
            exact ⟨.head _,by
              intro p t
              rcases List.mem_cons.mp t with rfl | hp
              · exact Rat.le_refl
              exact Rat.le_trans le (small p hp)⟩
        · next gt =>
            refine ⟨.tail _ m,?_⟩
            intro p t
            rcases List.mem_cons.mp t with rfl | hp
            · grind
            exact small p hp

theorem first_priority {ys : List (Offer V)} (h : first (xs ++ ys) = some o)
    (skip : o ∉ xs) : ∀ p ∈ xs, o.1 < p.1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at skip
    rw [List.cons_append,first] at h
    split at h
    · grind
    · next b e =>
        split at h
        · grind
        · next strict =>
            cases h
            exact List.forall_mem_cons.mpr ⟨by grind,ih e skip.2⟩

variable [DecidableEq V] {I : Instance V} {s : State V} {t : Rat} {x y : V}

theorem offered : o ∈ offers I s ↔
    (∃ x y, link I s x y = some o) ∨ ∃ x, expiry s x = some o := by
  simp [offers,I.complete]

theorem link_in (h : link I s x y = some o) : o ∈ offers I s :=
  offered.mpr (.inl ⟨x,y,h⟩)

theorem expiry_in (h : expiry s x = some o) : o ∈ offers I s :=
  (offered (I := I)).mpr (.inr ⟨x,h⟩)

theorem chosen (h : next I s = some o) :
    1 < s.roots.length ∧ o ∈ offers I s ∧ ∀ p ∈ offers I s, o.1 ≤ p.1 := by
  unfold next at h
  split at h
  · contradiction
  exact ⟨by omega,first_min h⟩

theorem chosen_link (h : next I s = some (t,.join x y)) :
    link I s x y = some (t,.join x y) := by
  rcases offered.mp (chosen h).2.1 with ⟨u,v,he⟩ | ⟨u,he⟩
  · have pair : u = x ∧ v = y := by
      simp only [link] at he
      split at he <;> (try split at he) <;> (try split at he) <;> grind
    rw [pair.1,pair.2] at he
    exact he
  · unfold expiry at he; split at he <;> grind

theorem chosen_expiry (h : next I s = some (t,.deactivate x)) :
    s.active x ∧ s.fixed (s.rep x) = false ∧ s.cash (s.rep x) = t := by
  rcases offered.mp (chosen h).2.1 with ⟨u,v,he⟩ | ⟨u,he⟩
  · simp only [link] at he
    split at he <;> try simp at he
    split at he <;> try simp at he
  · unfold expiry at he; split at he <;> grind

theorem priority (h : next I s = some (t,.deactivate x)) (p : Offer V)
    {u v : V} (e : link I s u v = some p) : t < p.1 := by
  unfold next at h
  split at h
  · contradiction
  unfold offers at h
  refine first_priority h ?_ p (List.mem_flatMap.mpr
    ⟨u,I.complete _,List.mem_filterMap.mpr ⟨v,I.complete _,e⟩⟩)
  intro mem
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,_,eq⟩ := List.mem_filterMap.mp m
  simp only [link] at eq
  split at eq <;> try simp at eq
  split at eq <;> try simp at eq

end Orienteering.Growth
