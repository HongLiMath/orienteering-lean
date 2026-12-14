import Orienteering.BandNetwork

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
    {vs o : List V} {finish : V}

open Program Poly

def boundSize (N : Nat) := 3*(largeSize q s.fineDepth N + s.fieldSize N + 1)

theorem boundSize_poly : Poly s.boundSize :=
  (constant 3).times (((largeSize_poly q s.fineDepth).plus s.fieldSize_poly).plus (constant 1))

theorem boundSize_le (I : Instance V) :
    Counts I (s.builder I) (s.boundSize I.vertices.length) := by
  intro a b ne R m
  obtain ⟨v₀,e₀⟩ := largeSize_bound I q s.fineDepth a b ne R m
  obtain ⟨v₁,e₁⟩ := s.fieldSize_bound I a b ne R m
  unfold builder Parallel.union boundSize
  rw [Parallel.lengths]
  constructor
  · simp only [Parallel.combine,Parallel.finish]
    omega
  omega

def tableScans (I : Instance V) (x y : V) (B : Rat) :=
  let g := family I (s.builder I) (Grid.size I)
  Param.visits (fun z : V × V => Program.scans (g z.1 z.2)) (queries I x y) +
    scanWork I x y B I.vertices.length (candidates I (Orienteering.walks g) x y)

def tableBound (N : Nat) :=
  let m := graphCount N * (columns (N+1)+1)
  N*2*inspectionsFor s.boundSize N + N*(m+m)*scanCharge N (N+1)

theorem table_poly : Poly s.tableBound := by
  have m := graphs.times cols
  have first := ((constant 2).times input).times (succ.plus (constant 3))
  have rest := (constant 2).times (succ.plus (constant 1))
  exact ((input.times (constant 2)).times (inspections_poly s.boundSize_poly)).plus
    ((input.times (m.plus m)).times ((first.plus rest).plus (constant 2)))

theorem tables_le (I : Instance V) (x y : V) (B : Rat) :
    s.tableScans I x y B ≤ s.tableBound I.vertices.length := by
  have h := sizes I (s.builder I) _ (Nat.le_refl _)
  apply Nat.add_le_add _ (outer_bounds I _ h x y B).2.2.2
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z mem
  apply query_bound I _ (Nat.le_refl _) (s.boundSize_le I)
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp mem
  obtain ⟨vx,vy⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact vx.symm
  exact vy

theorem uniform_tables :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      s.tableScans I a b B ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := s.table_poly
  exact ⟨C,k,fun _ _ I a b B => Nat.le_trans (s.tables_le I a b B) (h _)⟩

end Scales

end Orienteering.Discount.Carve
