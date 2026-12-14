import Orienteering.CommonPeel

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

variable {ps qs : List (V → Bool)} {p : V → Bool} {a : V} {i j : Nat}

namespace Addition
variable (u : Addition I A l r η fs s us ps)

include u in
theorem remove_bridge (fixed : A x = true) (finish : A y = true)
    (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : removeMenu I fs s ps p a x y i j ⊆ slot.menu) :
    Bridge slot (4 * l) (budget I us fs x y zs η)
      (extendedScore I fs s ps) (value I (largerSet I fs s ps p)) := by
  let f := historyTree fs s
  obtain ⟨trace,ord⟩ := u.removal fixed p
  have keep := (Wood.pruneTree_spec I f u.lists.2).1
  have start := keep.root (u.safe fixed) trivial
  have stop := keep.root (u.safe finish) trivial
  have c := trace.connected u.whole
  rw [extendedScore,Wood.score_eq,Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨conn,sub,_⟩ := ord.stage (f := f) c mem
  obtain ⟨⟨S,pt⟩,ys,rfl,m,credit,_,price⟩ :=
    Wood.menu_covers (f := f) I a i j ord c start stop mem
  refine ⟨_,items m,by rw [credit]; exact Rat.le_refl,?_⟩
  have ub := u.cost_bound fixed y zs incl trace conn (sub start) pt
  change (Wood.offer I f a x y i j ys).cost ≤ 2 * cost I (surviving fs ys) -
    2 * (I.d a y - I.d a x) at price
  dsimp only
  rw [target,base]
  grind

include u in
theorem removal_size (fixed : A x = true) (finish : A y = true)
    (a : V) (i j : Nat) (p : V → Bool) :
    (removeMenu I fs s ps p a x y i j).length ≤ I.vertices.length ∧
    ∀ e ∈ removeMenu I fs s ps p a x y i j,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  let f := historyTree fs s
  obtain ⟨trace,ord⟩ := u.removal fixed p
  have keep := (Wood.pruneTree_spec I f u.lists.2).1
  have sub := Wood.menu_collects (f := f) (g := f) ord (trace.connected u.whole)
    (keep.root (u.safe fixed) trivial) (keep.root (u.safe finish) trivial) I a i j
  have b := Wood.menu_size I f a x y i j (largerSet I fs s ps p) (removeOrder I fs s ps p)
  exact ⟨Nat.le_trans (Nat.le_of_eq b.1) (ord.length I),fun e m => ⟨sub e m,b.2 e m⟩⟩

include u in
theorem release_bridge (fixed : A x = true) (finish : A y = true)
    (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : release I fs s a x y i j ps ⊆ slot.menu) :
    Bridge slot (4 * l) (budget I us fs x y zs η)
      (extendedScore I fs s ps) (value I (kept I fs)) := by
  induction ps with
  | nil =>
    rw [extendedScore,List.append_nil]
    exact .stop _
  | cons p ps ih =>
    rw [release] at items
    have first := u.remove_bridge (p := p) (a := a) (i := i) (j := j) fixed finish zs incl slot
      target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    have rest := ih (u.restrict (fun _ m => .tail _ m))
      (fun _ m => items (List.mem_append.mpr (.inr m)))
    exact first.append (.decrease (tail_le u fixed) rest)

include u in
theorem release_size (fixed : A x = true) (finish : A y = true)
    (a : V) (i j : Nat) :
    (release I fs s a x y i j ps).length ≤ ps.length * I.vertices.length ∧
    ∀ e ∈ release I fs s a x y i j ps,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  induction ps with
  | nil => simp [release]
  | cons p ps ih =>
    have first := u.removal_size fixed finish a i j p
    have rest := ih (u.restrict (fun _ m => .tail _ m))
    rw [release]
    constructor
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add rest.1 first.1
    exact fun e m => (List.mem_append.mp m).elim (first.2 e) (rest.2 e)

end Addition

end

end Orienteering.Growth.Param
