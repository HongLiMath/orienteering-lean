import Orienteering.SideOrder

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

namespace Side
variable (u : Side I A l μ fee ε n fs s us H X B ps)

include u in
theorem remove_bridge (fixed : A x = true) (finish : A y = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (endpt : y ∈ xs)
    (zs : List V) (eqX : X = vertices x y zs) (holds : Prune.Sub X (members xs))
    (within : Prune.Sub (members xs) B)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : removeOne I fs s xs ps p a x y i j ⊆ slot.menu) :
    Bridge slot (4 * μ) (price I us fs x y zs fee ε n)
      (withExtras I fs s xs ps) (value I (bigger I fs s xs ps p)) := by
  let f := historyTree fs s
  obtain ⟨trace,ord⟩ := u.removal fixed p d root
  have keep := (Wood.survivors_ok f xs u.lists.2).1
  have start := keep.root (u.avoid fixed) root
  have stop := keep.root (u.avoid finish) endpt
  have c := trace.connected (Wood.induced_conn (u.hist.subtree d))
  rw [withExtras,Wood.localScore_eq,Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨conn,sub,_⟩ := ord.stage (f := f) c mem
  obtain ⟨⟨S,pt⟩,ys,rfl,m,credit,_,price⟩ :=
    Wood.menu_covers (f := f) I a i j ord c start stop mem
  refine ⟨_,items m,by rw [credit]; exact Rat.le_refl,?_⟩
  have ub := u.cost_bound fixed y zs eqX d holds within trace conn (sub start) pt
  change (Wood.offer I f a x y i j ys).cost ≤ 2 * cost I (surviving fs ys) -
    2 * (I.d a y - I.d a x) at price
  dsimp only
  rw [target,base]
  grind

include u in
theorem removal_size (fixed : A x = true) (finish : A y = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (endpt : y ∈ xs)
    (a : V) (i j : Nat) (p : V → Bool) :
    (removeOne I fs s xs ps p a x y i j).length ≤ I.vertices.length ∧
    ∀ e ∈ removeOne I fs s xs ps p a x y i j,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  let f := historyTree fs s
  obtain ⟨trace,ord⟩ := u.removal fixed p d root
  have keep := (Wood.survivors_ok f xs u.lists.2).1
  have sub := Wood.menu_collects (f := f) (g := f) ord (trace.connected (Wood.induced_conn (u.hist.subtree d)))
    (keep.root (u.avoid fixed) root) (keep.root (u.avoid finish) endpt) I a i j
  have b := Wood.menu_size I f a x y i j (bigger I fs s xs ps p) (order I fs s xs ps p)
  exact ⟨Nat.le_trans (Nat.le_of_eq b.1) (ord.length I),fun e m => ⟨sub e m,b.2 e m⟩⟩

include u in
theorem release_bridge (fixed : A x = true) (finish : A y = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (endpt : y ∈ xs)
    (zs : List V) (eqX : X = vertices x y zs) (holds : Prune.Sub X (members xs))
    (within : Prune.Sub (members xs) B)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : removeAll I fs s xs a x y i j ps ⊆ slot.menu) :
    Bridge slot (4 * μ) (price I us fs x y zs fee ε n)
      (withExtras I fs s xs ps) (ordinaryScore I fs s xs) := by
  induction ps with
  | nil =>
    rw [withExtras,List.append_nil]
    exact .stop _
  | cons p ps ih =>
    rw [removeAll] at items
    have first := u.remove_bridge (p := p) (a := a) (i := i) (j := j) fixed finish d root endpt zs eqX holds within slot
      target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    have rest := ih (u.restrict (fun _ m => .tail _ m))
      (fun _ m => items (List.mem_append.mpr (.inr m)))
    exact first.append (.decrease (tail_le u fixed d root) rest)

include u in
theorem release_size (fixed : A x = true) (finish : A y = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (endpt : y ∈ xs)
    (a : V) (i j : Nat) :
    (removeAll I fs s xs a x y i j ps).length ≤ ps.length * I.vertices.length ∧
    ∀ e ∈ removeAll I fs s xs a x y i j ps,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  induction ps with
  | nil => simp [removeAll]
  | cons p ps ih =>
    have first := u.removal_size fixed finish d root endpt a i j p
    have rest := ih (u.restrict (fun _ m => .tail _ m))
    rw [removeAll]
    constructor
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add rest.1 first.1
    exact fun e m => (List.mem_append.mp m).elim (first.2 e) (rest.2 e)

end Side

end

end Orienteering.Growth.Param
