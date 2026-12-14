import Orienteering.CarveCosts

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


open Program Poly

def known (I : Instance V) : Lists V := s.both I (fun _ _ => [])

def listSize (N : Nat) :=
  let m := graphCount N * (columns (N+1) + 1)
  m + m

theorem known_size (I : Instance V) :
    SizeBound (s.known I) (listSize I.vertices.length) I.vertices.length := by
  intro x y ne
  obtain ⟨h₀,w₀⟩ := list_bound I _ (Program.sizes I (networks I (settingFor q s.fineDepth))
    _ (Nat.le_refl _)) x y ne
  obtain ⟨h₁,w₁⟩ := list_bound I _ (Program.sizes I (s.network I) _ (Nat.le_refl _)) x y ne
  simp only [known,both,Landmarks.together,List.append_nil,List.length_append]
  refine ⟨Nat.add_le_add h₀ h₁,?_⟩
  intro p mem
  exact (List.mem_append.mp mem).elim (w₀ p) (w₁ p)

def outer (I : Instance V) (x y : V) (B : Rat) :=
  Param.visits (fun z : V × V => s.scansFor I z.1 z.2) (queries I x y) +
    scanWork I x y B I.vertices.length (candidates I (s.known I) x y)

def outerBound (N : Nat) :=
  N*2*s.scanCap N + N*(listSize N + listSize N)*scanCharge N (N+1)

theorem outer_poly : Poly s.outerBound := by
  have k := graphs.times cols
  have m := k.plus k
  have first := ((constant 2).times input).times (succ.plus (constant 3))
  have rest := (constant 2).times (succ.plus (constant 1))
  exact ((input.times (constant 2)).times s.scanCap_poly).plus
    ((input.times (m.plus m)).times ((first.plus rest).plus (constant 2)))

theorem outer_le (I : Instance V) (x y : V) (B : Rat) :
    s.outer I x y B ≤ s.outerBound I.vertices.length := by
  apply Nat.add_le_add _ (reduction_work I _ (s.known_size I) x y B).2.2.2
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z mem
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp mem
  obtain ⟨vx,vy⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact s.scans_le I _ _ vx.symm
  exact s.scans_le I _ _ vy

theorem uniform_outer :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      s.outer I a b B ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := s.outer_poly
  exact ⟨C,k,fun _ _ I a b B => Nat.le_trans (s.outer_le I a b B) (h _)⟩

end Scales

end Orienteering.Discount.Carve
