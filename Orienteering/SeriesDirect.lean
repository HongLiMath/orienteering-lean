import Orienteering.SeriesSupply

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

variable {cash : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


omit [DecidableEq V] in
theorem direct (pn : 1 ≤ n) (qs : Pairs V) : Routes n qs qs := by
  induction qs with
  | nil => exact .nil
  | cons e qs ih =>
    obtain ⟨x,y⟩ := e
    exact .cons (es := [(x,y)]) (.cons (.nil y)) pn ih

omit [DecidableEq V] in
theorem original_price (I : Instance V) (cs : List (Discount.Block V)) (H : Pairs V) :
    objective (metric I) cs 1 H ≤ total (metric I) H := by
  have k : 0 ≤ total (fun b => b.weight *
      (if Discount.load b H ≤ 2*1 then Discount.load b H else 2*1)) cs := by
    apply total_nonneg
    intro b _
    apply Rat.mul_nonneg b.pos
    split
    · exact total_nonneg _ (fun _ _ => by unfold crosses; split <;> grind)
    grind
  unfold objective
  grind

theorem direct_sum (g : Mix.Grid I A x l r η limit m js) (pp : 0 < p₀)
    (sep : Batch.Disjoint jobs) :
    total (pricesAt I A l r η p₀ Group.qs) jobs ≤
    total (metric I) (jobs.flatMap Group.qs) + precision I jobs η limit p₀ := by
  let fs := (run I A l).periods
  let gs := (run I A r).periods
  have u : total (toll I fs p₀) jobs ≤ (I.vertices.length : Rat)*limit/(p₀ : Rat) :=
    Rat.le_trans (Batch.batch_error I fs sep p₀ pp)
      (Batch.error_bound (record I A g.sides.1).1 g.fixed g.diam pp)
  have v : total (toll I gs p₀) jobs ≤ (I.vertices.length : Rat)*limit/(p₀ : Rat) :=
    Rat.le_trans (Batch.batch_error I gs sep p₀ pp)
      (Batch.error_bound (record I A g.sides.2.2).1 g.fixed g.diam pp)
  have sum (js : List (Group V)) (r : Rat) :
      total (fun _ => r) js = (js.length : Rat)*r := by
    induction js with
    | nil => change (0 : Rat) = 0*r; grind
    | cons j js ih => rw [total,List.length_cons,Rat.natCast_add,ih]; grind
  have le : total (fun j => objective (metric I) (Batch.table I fs j) 1 j.qs) jobs ≤
      total (fun j : Group V => total (metric I) j.qs) jobs :=
    Prune.Path.compare_sum _ _ _ (fun _ _ => original_price ..)
  unfold pricesAt quoteAt precision
  rw [Prune.Path.add_sum,Prune.Path.add_sum,Prune.Path.add_sum,sum,total_flat]
  grind

include c in
theorem Data.direct (pn : 1 ≤ n) :
    Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R Group.qs :=
  { c with comp := fun j m => ⟨Series.direct pn _,fun e me => ((c.loc j m).terms e me).2.2.2⟩ }

def directCost (I : Instance V) (d : Layout V) (η limit α : Rat) (p₀ : Nat) :=
  total (metric I) (d.groups.flatMap Group.qs) + precision I d.groups η limit p₀ +
    α + total (metric I) d.transitions

include c in
theorem Data.affordable {α' : Rat} (d : Placed I A anchors b.a (run I A l).periods
    (pricesAt I A l r η p₀ Group.qs) α' d₀ H) :
    Loops.Affordable I A (run I A l).periods anchors (directCost I d₀ η limit α' p₀) H := by
  obtain ⟨K,u,eq⟩ := d.panel
  have low := u.bound (H' := H) (record I A c.grid.sides.1).1 c.sep c.skip
    (fun _ m => eq.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  have e := perm_total eq (metric I)
  rw [total_append] at e
  have le := direct_sum c.grid c.pp c.sep
  exact ⟨d.paths,by unfold directCost; grind⟩


end Series

end Restricted

end Orienteering.Growth.Completion
