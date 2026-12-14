import Orienteering.BandAxisTerminal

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


omit [DecidableEq V] in
theorem select_eq (k : DP.Key) (ps : List (DP.Entry V)) :
    (DP.Packed.select k ps).out = DP.choose k ps := by
  induction ps with
  | nil => rfl
  | cons v vs ih =>
    simp only [DP.Packed.select,DP.choose,ih]
    cases DP.choose k vs <;> rfl

omit [DecidableEq V] in
theorem gather_eq (ps : List (DP.Entry V)) (ks : List DP.Key) :
    (DP.Packed.gather ps ks).out = ks.filterMap (fun k => DP.choose k ps) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [DP.Packed.gather,select_eq,ih,List.filterMap_cons]
    cases DP.choose k ps <;> rfl

/-- Inner tables must keep the unshortened emit list. In a push the
left list is copied, while the appended list is shared. -/
def expand (e : DP.Arc V) (ps : List (DP.Entry V)) :=
  let eligible := ps.filter (fun p => decide (p.node = e.src))
  let moved := Meter.walk (fun p => (⟨DP.push p e,p.path.length+12⟩ : Result _)) eligible
  (⟨ps++moved.out,moved.work+6*ps.length+4⟩ : Result _)

omit [DecidableEq V] in
theorem expand_eq (e : DP.Arc V) (ps : List (DP.Entry V)) :
    (expand e ps).out = DP.expand e ps := by
  simp only [expand,Meter.walk_out,DP.expand]

omit [DecidableEq V] in
theorem expand_le (e : DP.Arc V) (h : ∀ p ∈ rows, p.path.length ≤ k)
    (len : rows.length ≤ m) :
    (expand e rows).work ≤ m*(k+14)+6*m+5 := by
  let f := fun p : DP.Entry V => (⟨DP.push p e,p.path.length+12⟩ : Result _)
  let ps := rows.filter (fun p => decide (p.node = e.src))
  have le : ps.length ≤ m := Nat.le_trans (List.length_filter_le ..) len
  have j := Meter.walk_work f ps (m := k+12)
    (fun p mem => Nat.add_le_add_right (h p (List.mem_filter.mp mem).1) 12)
  have p := Nat.le_trans j (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 1)
  change (Meter.walk f ps).work ≤ m*(k+14)+1 at p
  change (Meter.walk f ps).work + 6*rows.length + 4 ≤ _
  omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
