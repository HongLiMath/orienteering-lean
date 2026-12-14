import Orienteering.BandAxisOrdinaryOffers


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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}

open Wood.Measure

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}




def firstRows (m : Nat) (a : Result (List F)) :=
  (⟨a.out.take m,a.work+4*(m+1)⟩ : Result _)

theorem first_rows_le {a : Result (List F)} (b : m ≤ n) (w : Fits a k) :
    Fits (firstRows m a) (k+4*(n+1)) := by
  refine ⟨Nat.add_le_add w.work (Nat.mul_le_mul_left _ (Nat.succ_le_succ b)),?_⟩
  exact Nat.le_trans (List.take_sublist _ _).length_le
    (Nat.le_trans w.size (Nat.le_add_right ..))

def releaseOne (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) (p : V → Bool) :=
  let a := frameRules b.H fs j flags
  let c := omitRule j I a.out (some p)
  let u := pruneAt I b fs s j xs c.out
  let v := pruneAt I b fs s j u.out.1 a.out
  let rows := offerStages I b fs j u.out.1 v.out.2
  charged (a.work+c.work+u.work+v.work) (firstRows I.vertices.length rows)

theorem release_one_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) (p : V → Bool) :
    (releaseOne I b fs s j xs flags p).out = Return.removeOne I b fs s xs flags p := by
  simp only [releaseOne,charged,firstRows,stages_out,prune_eq,omitted,flags_eq,
    Return.removeOne,Return.bigger,Return.order,Wood.restore]

def oneRate (n j : Nat) := ruleCost n j+maskWork n j+pruneCost n j+pruneCost n j+
  (stageCost n j+4*(n+1))+4

theorem release_one_le (w : ForestSize I b fs n) (hx : xs.length ≤ n)
    (num : fs.length+flags.length ≤ n) (s : State V) (j : Nat) (p : V → Bool) :
    Fits (releaseOne I b fs s j xs flags p) (oneRate n j) := by
  have a := flags_le w.plan.paths num j
  have c := omit_bound w.vertices a.2 j (some p)
  have u := prune_le w hx c.2 s j
  have v := prune_le w u.1 a.2 s j
  exact charge_le (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.1 c.1) u.2.2) v.2.2)
    (first_rows_le w.vertices (stages_bound w.vertices w.links w.plan u.1 v.2.1 j))

theorem one_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => oneRate (f N) (g N) :=
  let z := prune_poly p q
  let a := (((rule_poly p q).plus (mask_work_poly p q)).plus z).plus z
  (a.plus ((stages_poly p q).plus ((constant 4).times (p.plus (constant 1))))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
