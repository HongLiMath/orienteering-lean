import Orienteering.LayerSchedule

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}


def Retains (w : Wood V) (H : Region V → Prop) :=
  ∀ ⦃D⦄, H D → Connected w.graph full D

def fitted (hf : History I A l fs s) (_g : History I A h gs q)
    (keep : Retains w (joint fs s gs q)) : Hierarchy V where
  block := Layer I (through w fs s)
  rule := pieces fs gs (joint fs s gs q)
  member := fun rule => through_block hf (piece_member rule).1 (keep (piece_member rule))
  nested := layer_nested
  refine := layer_binary

theorem fitted_spec (hf : History I A l fs s) (hg : History I A h gs q)
    (keep : Retains w (joint fs s gs q)) :
    Lists (fitted hf hg keep) (layerList I (through w fs s)) (commonRules I gs q fs s) :=
  ⟨layer_spec I _,common_other hf hg⟩

theorem fitted_safe (hf : History I A l fs s) (hg : History I A h gs q)
    (keep : Retains w (joint fs s gs q)) (start : A x = true) : Safe (fitted hf hg keep) x :=
  fun _ d => piece_safe (H := joint fs s gs q) hf hg start d

theorem fitted_connected (hf : History I A l fs s) (hg : History I A h gs q)
    (keep : Retains w (joint fs s gs q)) : Compatible (fitted hf hg keep) w.graph full :=
  fun _ _ _ d _ => layer_connected (I := I) (through_subset w fs s) d

theorem fitted_keeps (hf : History I A l fs s) (hg : History I A h gs q)
    (keep : Retains w (joint fs s gs q)) :
    ∀ D, joint fs s gs q D → (fitted hf hg keep).block D :=
  fun _ d => through_block hf d.1 (keep d)

end Wood

end Orienteering.Growth.Param
