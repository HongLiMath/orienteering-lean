import Orienteering.CarveExpense

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


def regionMask (I : Instance V) (a : V) (i j : Strip.State V) (z : V) :=
  decide (z ∉ Strip.past I a i ∧ z ∈ Strip.past I a j)

/-- Compute the reward of a candidate only on vertices assigned between the
two boundaries. Its route and all distances remain in the original metric. -/
def offered (I : Instance V) (a b : V) (R : Rat) (i j : Strip.State V) (y : V) :=
  s.library (muted I (regionMask I a i j)) a R (Strip.loc a b i) y

def additions (I : Instance V) (a b : V) (R : Rat) :=
  let base := simpleFields I a b R (outside R)
  (Strip.states I).flatMap fun i => (Strip.states I).flatMap fun j =>
    I.vertices.flatMap fun y => (s.offered I a b R i j y).map fun w =>
      (⟨portId I base i,portId I base j,.walk y w⟩ : Loops.Proposal V)

def draft (I : Instance V) (a b : V) (R : Rat) : Draft V :=
  { simpleFields I a b R (outside R) with extraWalks := s.additions I a b R }

def book (I : Instance V) (a b : V) (R : Rat) :=
  (s.draft I a b R).makeBook I a b

theorem ready (I : Instance V) (a b : V) (R : Rat) :
    Loops.Ready I a b (s.book I a b R) (outside R) := by
  have h := simple_ready I a b R (outside R)
  refine ⟨h.cap,h.cuts,h.fields,?_⟩
  exact fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))

theorem scaled (I : Instance V) (a b : V) (pos : 0 < R) :
    Accuracy.Scaled I R (s.book I a b R) := ⟨pos,rfl,rfl,rfl⟩

theorem add_mem {w : List V} (mem : w ∈ s.offered I a₀ finish R i j y) :
    let args := s.draft I a₀ finish R
    (⟨portId I args i,portId I args j,.walk y w⟩ : Loops.Proposal V) ∈
      (s.book I a₀ finish R).fixed :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,Strip.all_states I i,
    List.mem_flatMap.mpr ⟨j,Strip.all_states I j,
      List.mem_flatMap.mpr ⟨y,I.complete y,List.mem_map.mpr ⟨w,mem,rfl⟩⟩⟩⟩))

end Scales

end Orienteering.Discount.Carve
