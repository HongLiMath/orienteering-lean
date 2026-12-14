import Orienteering.Records

/-! A local way to justify simultaneous composition of the interval menus.
The blocks below are blocks of the processing schedule only. They do not
refer to primal-dual growth. -/
namespace Orienteering.DP
variable {V : Type}

/-- The schedule is stored last arc first. Every option in a slot occurs
between the same two states, in the right part of the schedule. Other
arcs, including those from unrelated guesses, may occur anywhere. -/
inductive Layout : Nat → Nat → List (Arc V) → List (Slot V) → Prop where
  | empty (v : Nat) (es : List (Arc V)) : Layout v v es []
  | next {u v w : Nat} {s : Slot V} {ss : List (Slot V)} {later : List (Arc V)}
      (block : List (Arc V)) :
      (∀ e ∈ s.menu, e ∈ block ∧ e.src = u ∧ e.dst = v) →
      Layout v w later ss →
      Layout u w (later ++ block) (s :: ss)

theorem Run.ignore {g : Graph V} {p : Entry V} {es : List (Arc V)}
    (hr : Run g es p) (xs : List (Arc V)) : Run g (xs ++ es) p := by
  induction xs with
  | nil => exact hr
  | cons x xs ih => exact .skip x ih

theorem Run.pick {g : Graph V} {p : Entry V} {es : List (Arc V)}
    (hr : Run g es p) {xs : List (Arc V)} {e : Arc V}
    (hm : e ∈ xs) (h : p.node = e.src) : Run g (xs ++ es) (push p e) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hm
  rw [List.append_assoc]
  exact Run.ignore (.take e (hr.ignore r) h) l

theorem Layout.realize {u v : Nat} {es : List (Arc V)} {ss : List (Slot V)}
    (layout : Layout u v es ss) {chosen : List (Arc V)} (sel : Selection ss chosen)
    {g : Graph V} {p : Entry V} {history : List (Arc V)}
    (hr : Run g history p) (hu : p.node = u) :
    ∃ q, Run g (es ++ history) q ∧ q.node = v ∧ q.steps = p.steps + ss.length ∧
      q.credit = p.credit + score chosen ∧ q.cost = p.cost + cost chosen := by
  induction layout generalizing p history chosen with
  | empty v es =>
    cases sel
    exact ⟨p, hr.ignore es, hu, rfl, (Rat.add_zero _).symm, (Rat.add_zero _).symm⟩
  | @next u v w s ss later block paths tail ih =>
    cases sel with
    | @cons _ e _ chosen hm rest =>
      obtain ⟨hem,hes,hed⟩ := paths e hm
      have step := hr.pick hem (hu.trans hes.symm)
      obtain ⟨q,hq,hw,hn,hval,hcost⟩ := ih rest step hed
      rw [List.append_assoc]
      refine ⟨q, hq, hw, ?_, ?_, ?_⟩
      · simp only [List.length_cons, push] at hn ⊢
        omega
      · change q.credit = p.credit + (e.credit + score chosen)
        rw [← Rat.add_assoc]
        exact hval
      · change q.cost = p.cost + (e.cost + cost chosen)
        rw [← Rat.add_assoc]
        exact hcost

theorem embeds_of_layout {g : Graph V} {n : Nat} {s : Stage V}
    (layout : Layout 0 g.sink g.edges s.slots)
    (count : s.slots.length ≤ 2 * n) (init : 0 ≤ g.initial) : Embeds g n s := by
  intro es sel
  obtain ⟨p,hr,he,hn,hv,hc⟩ := layout.realize sel (Run.init (g := g)) rfl
  rw [List.append_nil] at hr
  simp only [start, Nat.zero_add, Rat.zero_add] at hn hv hc
  exact ⟨p, hr, he, hn ▸ count, by grind, by grind⟩

end Orienteering.DP
