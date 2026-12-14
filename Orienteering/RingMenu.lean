import Orienteering.PairLabels

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}


structure Slice (V : Type) where
  parent : Block V
  trip : Trip V

structure Ring (V : Type) where
  root : V
  left : Slice V
  right : Slice V

def Ring.arcs (z : Ring V) := closed z.root z.left.trip z.right.trip
def Ring.sides (z : Ring V) := [z.left,z.right]

def own (I : Instance V) (A : V → Bool) (lam g : Rat) (base : V → Bool) (b : Block V) :=
  (segment I A lam g base b).map (Slice.mk b)

def catalog (I : Instance V) (A : V → Bool) (lam g : Rat) (base : V → Bool) :=
  (increments (run I A lam).periods).filterMap (own I A lam g base)

def linksFor (xs : List V) (cs : List (Slice V)) :=
  xs.flatMap fun w => cs.flatMap fun u => cs.map fun v => Ring.mk w u v

def systems {U : Type} (xs : List U) : Nat → List (List U)
  | 0 => [[]]
  | n+1 =>
    let smaller := systems xs n
    xs.flatMap fun e => smaller.map fun vs => e :: vs

def menu (I : Instance V) (A : V → Bool) (lam g : Rat) (base : V → Bool) (n : Nat) :=
  systems (linksFor I.vertices (catalog I A lam g base)) n

omit [DecidableEq V] in
theorem system_mem {U : Type} {xs ys : List U} (len : ys.length = n) (sub : ys ⊆ xs) :
    ys ∈ systems xs n := by
  subst n
  induction ys with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
    have m := sub (List.mem_cons_self (a := y))
    have k := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨ys,k,rfl⟩⟩

def SeparateParts (a b : Slice V) := Separate a.parent b.parent

def Certified (I : Instance V) (A : V → Bool) (lam t g : Rat) (base : V → Bool) (u : Slice V) :=
  Suitable I A lam t g base u.parent ∧ Paid I (run I A lam).periods g t base u.parent u.trip ∧
    u ∈ catalog I A lam g base

theorem select_segments (fixed : A u = true) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (ok : ∀ b ∈ pack, Suitable I A lam t g base b) :
    ∃ paths : List (Slice V), paths.map Slice.parent = pack ∧
      ∀ h ∈ paths, Certified I A lam t g base h := by
  induction pack with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons b pack ih =>
    obtain ⟨m,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨q,k,paid⟩ := segment_spec fixed pos tp gp m
    obtain ⟨paths,eq,rest⟩ := ih tail
    have listed : Slice.mk b q ∈ catalog I A lam g base :=
      List.mem_filterMap.mpr ⟨b,m.listed,by simp [own,k]⟩
    exact ⟨⟨b,q⟩::paths,by simp [eq],List.forall_mem_cons.mpr ⟨⟨m,paid,listed⟩,rest⟩⟩


end Reserve

end Orienteering.Discount
