import Orienteering.RingSelection

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


def earned (fs : List (Frame V)) (paths : List (Slice V)) :=
  (increments fs).filter (fun c => paths.any (fun h => uses h.trip c))

def rewardFor (fs : List (Frame V)) (z : Ring V) :=
  2 * (total Block.weight (credit fs z.left.trip) + total Block.weight (credit fs z.right.trip))

def walk (rings : List (Ring V)) := rings.flatMap Ring.arcs

theorem exclusive (l : Certified I A lam t g base h) {j : Slice V}
    (r : Certified I A lam t g base j) (d : SeparateParts h j)
    (nest : Nested (increments (run I A lam).periods))
    (m : b ∈ increments (run I A lam).periods) (use : uses h.trip b) :
    ¬ uses j.trip b := by
  intro bad
  have off := Paid.separate l.2.1 r.2.1 nest d l.1.listed r.1.listed
    _ (List.mem_filter.mpr ⟨m,use⟩) _ (List.mem_filter.mpr ⟨m,bad⟩)
  obtain ⟨x,mx⟩ := Batch.inhabited m
  exact off x mx mx

theorem earn_once (pos : 0 ≤ lam) (ok : ∀ h ∈ paths, Certified I A lam t g base h)
    (sep : paths.Pairwise SeparateParts) :
    let fs := (run I A lam).periods
    total Block.weight (earned fs paths) =
      total (fun h => total Block.weight (credit fs h.trip)) paths := by
  dsimp only
  induction paths with
  | nil => simp [earned,Batch.sum_filter,total,Prune.sum_zero]
  | cons h xs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp ok
    obtain ⟨d,p⟩ := List.pairwise_cons.mp sep
    have tail := ih r p
    rw [total,← tail]
    unfold earned credit
    rw [Batch.sum_filter,Batch.sum_filter,Batch.sum_filter,← Prune.Path.add_sum]
    apply congr_total
    intro b m
    simp only [List.any_cons]
    by_cases key : uses h.trip b
    ·
      have no : ¬xs.any (fun j => uses j.trip b) := by
        intro bad
        obtain ⟨j,k,yes⟩ := List.any_eq_true.mp bad
        exact exclusive l (r j k) (d j k) (laminar (record I A pos).1) m key yes
      simp [no,key,Rat.add_zero]
    simp [key,Rat.zero_add]

theorem ValidRings.parts (ok : ValidRings I A lam t g k δ base rings) :
    ∀ h ∈ allSides rings, Certified I A lam t g base h := by
  intro h m
  obtain ⟨z,mz,k⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp k with rfl | r
  · exact (ok.valid z mz).left
  have eq := List.mem_singleton.mp r
  exact eq.symm ▸ (ok.valid z mz).right

theorem ValidRings.price (ok : ValidRings I A lam t g k δ base rings) (pos : 0 ≤ lam) :
    let fs := (run I A lam).periods
    2*total Block.weight (earned fs (allSides rings)) = total (rewardFor fs) rings := by
  dsimp only
  rw [earn_once pos ok.parts ok.apart,allSides,total_flat,← total_scale]
  apply congr_total
  intro z _
  simp only [Ring.sides,total,Rat.add_zero,rewardFor]


end Reserve

end Orienteering.Discount
