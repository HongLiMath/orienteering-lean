import Orienteering.BandAxisTransferMatrix

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}


omit [DecidableEq V] in
theorem centres_size (ok : ∀ p ∈ ps, Short M p) :
    (centres ps).length ≤ ps.length*M := by
  induction ps with
  | nil => simp [centres]
  | cons p ps ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    specialize ih t
    rw [List.length_cons,Nat.succ_mul ps.length]
    cases p with
    | gap _ => exact Nat.le_trans ih (Nat.le_add_right ..)
    | win _ plan _ =>
      have := h.1
      rw [centres,List.length_append]
      omega

def trimTable (c : Parameters) (I : Instance V) (x : V) (g β : Rat) (w : Guess V) :=
  let ctr := centres w.steps
  let t := tabulate I false (fun v =>
    ⟨trim c I x g β w v,32*(I.vertices.length+ctr.length+w.fine.length+1)⟩)
  (⟨t.out,t.work+16*(ctr.length+w.steps.length+1)⟩ : Result _)

def trimWork (c : Parameters) (N : Nat) :=
  tabWork N (32*(N+c.M*c.M+c.U+1))+16*(c.M*c.M+c.M+1)

theorem trim_eq (c : Parameters) (I : Instance V) (x : V) (g β : Rat) (w : Guess V) :
    (trimTable c I x g β w).out = trim c I x g β w := by
  simp only [trimTable,tabulated]

theorem trim_le (I : Instance V) (x : V) (g β : Rat) (ok : Bounded c.M c.U w) :
    (trimTable c I x g β w).work ≤ trimWork c I.vertices.length := by
  have ctr := Nat.le_trans (centres_size ok.2.2.2) (Nat.mul_le_mul_right _ ok.2.2.1)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left 16 (Nat.add_le_add_right
    (Nat.add_le_add ctr ok.2.2.1) 1))
  apply tab_le
  exact fun _ => Nat.mul_le_mul_left 32 (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left ctr _) ok.2.1) 1)

theorem trim_poly (c : Parameters) : Poly (trimWork c) :=
  (tab_poly input ((constant 32).times (((input.plus (constant _)).plus (constant _)).plus
    (constant _)))).plus (constant _)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
