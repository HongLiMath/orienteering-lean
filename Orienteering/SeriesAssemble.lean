import Orienteering.SeriesDivide

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}


def StripsCovered (I : Instance V) [DecidableEq V] (a b : V) (args : Draft V) (R ε : Rat) :=
  ∀ i j vs, Strip.Ends (Strip.loc a b i) (Strip.loc a b j) vs → vs.Nodup →
    Strip.Limited I a R vs → Strip.Small I a R vs →
    Strip.past I a i ⊆ Strip.past I a j → Strip.Inside I a i j vs → 2 ≤ vs.length →
      FundedStrip I a b args R ε i j vs

theorem assemble_strips (serves : StripsCovered I a b₀ args R' ε) (pos : 0 < R')
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R' vs) (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) :
    FundedStrip I a b₀ args R' ε loS hiS vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs loS hiS with
  | ind k ih =>
    rcases Strip.split_or_small I a R' vs with sm | ⟨xs,x,y,ys,rfl,big⟩
    · cases vs with
      | nil =>
        obtain ⟨_,e⟩ := ed.1
        contradiction
      | cons x vs =>
        cases vs with
        | nil => exact FundedStrip.single (by grind) ed sub inside
        | cons y ys => exact serves _ _ _ ed nd lim sm sub inside (by simp)
    obtain ⟨le,re⟩ := Strip.restrict_ends ed
    obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
    obtain ⟨pre,post,_⟩ := Strip.midpoint (by grind) lim big
    have left : Strip.Inside I a loS (.before x y) (xs++[x]) := by
      intro v m
      exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a x y v).mpr (pre v m)⟩
    have right : Strip.Inside I a (.after x y) hiS (y::ys) := by
      intro v m
      exact ⟨fun hv => post v m ((Strip.side_iff I a x y v).mp hv),
        (inside v (List.mem_append.mpr (.inr m))).2⟩
    have ml := left x (List.mem_append.mpr (.inr (.head _)))
    have mr := right y (.head _)
    have sl : Strip.past I a loS ⊆ Strip.past I a (.before x y) := Strip.nested I x ml.1 ml.2
    have sr : Strip.past I a (.after x y) ⊆ Strip.past I a hiS := Strip.nested_right I y mr.2 mr.1
    have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have L := ih _ lk (loS := loS) (hiS := .before x y) le lnd (Strip.limit_left lim) sl left rfl
    have U := ih _ rk (loS := .after x y) (hiS := hiS) re rnd (Strip.limit_right lim) sr right rfl
    exact FundedStrip.join (by grind) lim big nd L U


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
