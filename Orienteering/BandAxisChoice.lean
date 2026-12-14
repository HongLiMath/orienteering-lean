import Orienteering.BandAxisNets

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}


theorem Windows.choice (wins : Windows c I a x y g vs (gaps ps) ps es n)
    (net : Nets c I g β k k' vs) (start : x ∈ vs) (last : y ∈ vs)
    (pins : markers x y ps ⊆ vs)
    (size : n ≤ c.M) (steps : ps.length ≤ c.M)
    (cap : 2+(markers x y ps).length+3*n+n*(k'+1) ≤ c.M)
    (maxF : n*(k+1) ≤ c.U) :
    ∃ w ∈ guesses I c.M c.U, w.steps = ps ∧ mandatory x y w ⊆ w.anchors ∧
      Sampling c I x g β w vs := by
  have rootsIn := wins.contents.1
  have inV := List.Subset.trans (root_subset ps) rootsIn
  obtain ⟨S,P,lenS,lenP,thin,extra,near,ch⟩ :=
    gather I (centres ps) (fun z m => net.nets vs (List.infix_refl _) z (inV m))
  let Z := x :: y :: (markers x y ps ++ roots ps)
  let w : Guess V := ⟨Z++P,S,ps⟩
  obtain ⟨cl,rl,each⟩ := wins.bound
  have short : ∀ p ∈ ps, Short c.M p := by
    intro p m
    have := each p m
    cases p <;> simp only [Short] at this ⊢ <;> first | trivial | omega
  have b : Bounded c.M c.U w := by
    have h₁ : (centres ps).length*(k+1) ≤ n*(k+1) := Nat.mul_le_mul_right _ cl
    have h₂ : (centres ps).length*(k'+1) ≤ n*(k'+1) := Nat.mul_le_mul_right _ cl
    refine ⟨?_,Nat.le_trans lenS (Nat.le_trans h₁ maxF),steps,short⟩
    change (Z++P).length ≤ _
    simp only [Z,List.length_append,List.length_cons]
    omega
  have mark : Z ⊆ vs := by
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact start
    rcases List.mem_cons.mp m with rfl|m
    · exact last
    exact (List.mem_append.mp m).elim (fun h => pins h) (fun h => rootsIn h)
  refine ⟨w,(guess_mem I).mpr b,rfl,fun _ m => List.mem_append.mpr (.inl m),
    thin,?_,inV,net.radius x start,?_,ch⟩
  · intro _ m
    exact (List.mem_append.mp m).elim (fun h => mark h) (fun h => extra h)
  intro v m
  obtain ⟨z,mz,d⟩ := near v m
  exact ⟨z,List.mem_append.mpr (.inr mz),d⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
