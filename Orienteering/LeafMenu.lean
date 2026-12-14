import Orienteering.LeafWalk

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {M : Region V} {a x y : V} {i j : Nat}

omit [DecidableEq V] in
theorem Order.stage (h : Order (Charged T E f.graph M) U Z vs)
    (c : Connected f.graph U full) (m : (F,v) ∈ states U vs) :
    Connected f.graph F full ∧ Prune.Sub Z F ∧ Charged T E f.graph M F v := by
  induction h with
  | stop => simp [states] at m
  | @del U Z w ws live step tail ih =>
    rw [states,List.mem_cons] at m
    rcases m with eq | later
    · cases eq; exact ⟨c,(Steps.sub (.del live step tail.steps)),step⟩
    obtain ⟨S,d⟩ := step
    obtain ⟨u,z,edge⟩ := d.leaf
    exact ih (c.remove edge) later

def offer (I : Instance V) (f : Wood V) (a x y : V) (i j : Nat) (xs : List V) : DP.Arc V :=
  let w := walk I f x y xs
  ⟨i,j,x :: w,value I xs,length I x y w + I.d a x - I.d a y,0⟩

def menu (I : Instance V) (f : Wood V) (a x y : V) (i j : Nat) (xs vs : List V) :=
  (views xs vs).map (fun z => offer I f a x y i j z.1)

theorem menu_size (I : Instance V) (f : Wood V) (a x y : V) (i j : Nat) (xs vs : List V) :
    (menu I f a x y i j xs vs).length = vs.length ∧
    ∀ e ∈ menu I f a x y i j xs vs, e.emit.length ≤ 2 * I.vertices.length + 1 := by
  constructor
  · rw [menu,List.length_map,views_size]
  intro e m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact Nat.succ_le_succ (tour_size ..)

theorem offer_ok (I : Instance V) (a : V) (i j : Nat) (whole : Connected f.graph (members xs) full)
    (start : x ∈ xs) (finish : y ∈ xs) :
    let e := offer I f a x y i j xs
    e.credit = rewardSet I (members xs) ∧ e.credit ≤ value I (e.emit ++ [y]) ∧
    e.cost ≤ 2 * cost I (induced f xs) - 2 * (I.d a y - I.d a x) := by
  obtain ⟨sub,price⟩ := walk_ok I whole start finish
  refine ⟨Strip.same_value I xs,value_mono I (fun _ m => sub m),?_⟩
  change length I x y (walk I f x y xs) + I.d a x - I.d a y ≤ _
  have := I.triangle a x y
  grind

/-- At every actual deletion, the menu contains a route collecting the
entire current set. Its cost uses the induced tree before that deletion. -/
theorem menu_covers (I : Instance V) (a : V) (i j : Nat)
    (h : Order (Charged T E f.graph M) (members xs) Z vs)
    (c : Connected f.graph (members xs) full) (start : Z x) (finish : Z y)
    (m : (F,v) ∈ states (members xs) vs) :
    Charged T E f.graph M F v ∧
    ∃ ys, F = members ys ∧ offer I f a x y i j ys ∈ menu I f a x y i j xs vs ∧
      let e := offer I f a x y i j ys
      e.credit = rewardSet I F ∧ e.credit ≤ value I (e.emit ++ [y]) ∧
      e.cost ≤ 2 * cost I (induced f ys) - 2 * (I.d a y - I.d a x) := by
  obtain ⟨conn,sub,charged⟩ := h.stage c m
  rw [← views_eq] at m
  obtain ⟨⟨ys,w⟩,mem,eq⟩ := List.mem_map.mp m
  cases eq
  exact ⟨charged,ys,rfl,List.mem_map.mpr ⟨_,mem,rfl⟩,offer_ok I a i j conn (sub start) (sub finish)⟩

end Wood

end Orienteering.Growth.Param
