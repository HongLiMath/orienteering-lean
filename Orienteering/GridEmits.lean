import Orienteering.GridWalks

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}

variable {a : V} {i' j' : Nat} {e : Arc V}


def Encodes (I : Instance V) (a x y : V) (i j : Nat) (e : Arc V) :=
  ∃ p : List V, e = ⟨i,j,x :: p,e.credit,length I x y p + I.d a x - I.d a y,0⟩

namespace Wood
variable {f w b : Wood V} {xs vs : List V} {es : Pairs V}

theorem menu_encodes (m : e ∈ menu I w a x y i' j' xs vs) : Encodes I a x y i' j' e := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact ⟨walk I w x y z.1,rfl⟩

theorem step_encodes (m : e ∈ stepMenu I f w bs ps a x y i' j' i j) :
    Encodes I a x y i' j' e := by
  unfold stepMenu at m
  split at m
  · exact menu_encodes m
  contradiction

theorem across_encodes (m : e ∈ acrossTrees I f b fs s ps a x y i' j' es) :
    Encodes I a x y i' j' e := by
  induction es generalizing f with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨u,z⟩ := p
    rw [acrossTrees] at m
    exact (List.mem_append.mp m).elim (fun t => step_encodes t) (fun t => ih t)

end Wood

theorem release_encodes (m : e ∈ release I fs s a x y i' j' ps) :
    Encodes I a x y i' j' e := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [release] at m
    exact (List.mem_append.mp m).elim (fun t => Wood.menu_encodes t) ih

theorem all_encodes (m : e ∈ allWalks I A a x y i' j' js limit η n) :
    Encodes I a x y i' j' e := by
  rcases List.mem_append.mp m with m | m
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact ⟨ordinary I A t x y,rfl⟩
  obtain ⟨⟨l,r⟩,_,m⟩ := List.mem_flatMap.mp m
  exact (List.mem_append.mp m).elim (fun t => Wood.across_encodes t) (fun t => release_encodes t)

end Orienteering.Growth.Param
