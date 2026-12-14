import Orienteering.Trim

/-! Count rational bands instead of integrating a step function. A
repeat crossing pays twice the width, while a missing candidate cut
needs a charge of only one width. -/
namespace Orienteering.Prune.Path
open DP Classical
noncomputable section
variable {V : Type} {u v : V} {xs : List V} {ins outs : Pairs V}
    {d : V → V → Rat} {ds levels : List (Atom V)}

theorem count_cases (D : Region V) (es : Pairs V) :
    count D es = 0 ∨ count D es = 1 ∨ 2 ≤ count D es := by
  induction es with
  | nil => exact .inl rfl
  | cons e es ih =>
    change indicator D e + count D es = 0 ∨ indicator D e + count D es = 1 ∨
      2 ≤ indicator D e + count D es
    unfold indicator
    split
    · simp only [Rat.zero_add]; exact ih
    · rcases ih with h | h | h
      · rw [h]; decide +kernel
      · rw [h]; decide +kernel
      · right; right; grind

def good (u v : V) (ins : Pairs V) (a : Atom V) :=
  ¬ (a.cell u ↔ a.cell v) ∧ count a.cell ins = 0

def excluded (u v : V) (ins : Pairs V) (a : Atom V) :=
  if good u v ins a then 0 else a.price

def missed (u v : V) (ins : Pairs V) (allow : Atom V → Prop) (a : Atom V) :=
  if good u v ins a ∧ ¬ allow a then a.price else 0

def Maximal (u v : V) (ins outs : Pairs V) (allow : Atom V → Prop) (levels : List (Atom V)) :=
  ∀ a ∈ levels, good u v ins a → allow a → count a.cell outs = 1 → False

theorem band (split : (ins++outs).Perm (steps u v xs)) (allow : Atom V → Prop) (a : Atom V)
    (blocked : good u v ins a → allow a → count a.cell outs = 1 → False) :
    2 * a.price ≤ count a.cell outs * a.price + 2 * excluded u v ins a + missed u v ins allow a := by
  have pos := a.nonneg
  by_cases g : good u v ins a
  · have endp := end_crossing a.cell u v xs
    have eq : count a.cell ins + count a.cell outs = count a.cell (steps u v xs) := by
      rw [← count_split]
      exact sum_perm _ split
    rw [indicator,if_neg g.1,← eq,g.2,Rat.zero_add] at endp
    rw [excluded,if_pos g,missed]
    have le := Rat.mul_le_mul_of_nonneg_right endp pos
    rw [Rat.one_mul] at le
    by_cases ok : allow a
    · have h2 : 2 ≤ count a.cell outs := by
        have := count_cases a.cell outs
        have := blocked g ok
        grind
      have := Rat.mul_le_mul_of_nonneg_right h2 pos
      split <;> grind
    · rw [if_pos ⟨g,ok⟩]
      grind
  · have := Rat.mul_nonneg (count_nonneg a.cell outs) pos
    rw [excluded,if_neg g,missed]
    split <;> grind

theorem all_bands (split : (ins++outs).Perm (steps u v xs)) {allow : Atom V → Prop}
    (maximal : Maximal u v ins outs allow levels) :
    2 * total Atom.price levels ≤ total (fun a => count a.cell outs * a.price) levels +
      2 * total (excluded u v ins) levels + total (missed u v ins allow) levels := by
  induction levels with
  | nil => simp only [total]; grind
  | cons a ls ih =>
    have := band split allow a (maximal a (.head _))
    specialize ih (fun b m => maximal b (.tail _ m))
    simp only [total]
    grind

/-- The remaining geometric obligations are edge domination, loss of
height, exclusion around enlarged subpaths, and the width of unlisted
or unusable cuts. -/
theorem maximal_bound (sub : ins.Sublist (steps u v xs))
    (split : (ins++outs).Perm (steps u v xs)) (edge : Dominated d ds levels u v outs)
    {allow : Atom V → Prop} (maximal : Maximal u v ins outs allow levels)
    {loss removed omitted : Rat}
    (height : total (separation u v) ds ≤ total Atom.price levels + loss)
    (windows : total (excluded u v ins) levels ≤ removed)
    (spacing : total (missed u v ins allow) levels ≤ omitted) :
    total (separation u v) ds - (slack d ds u v xs - inside d ds ins) ≤
      2*loss + 2*removed + omitted := by
  have := variation sub split edge
  have := all_bands split maximal
  grind

def Control (d : V → V → Rat) (ds : List (Atom V)) (u v : V) (xs : List V)
    (ins : Pairs V) (B : Rat) :=
  total (separation u v) ds ≤ B ∨
  ∃ outs levels allow T H ρ φ ψ removed omitted, (ins++outs).Perm (steps u v xs) ∧
    Coordinates d ds levels u v outs T H ρ φ ψ ∧ Maximal u v ins outs allow levels ∧
    total (separation u v) ds = 2*T ∧ total Atom.price levels = 2*T - 6*ρ ∧
    total (excluded u v ins) levels ≤ removed ∧
    total (missed u v ins allow) levels ≤ omitted ∧ 12*ρ + 2*removed + omitted ≤ B

/-- Full input for an adjusted interval, including the separate
allowance for a possible change of routing. -/
def Adjusted (I : Instance V) (rows : V → List (Atom V)) (X : Region V)
    (L C U Ω Ωi time change δ : Rat) : Prop :=
  let ds := I.vertices.flatMap rows
  ∃ (d : V → V → Rat) (u v : V) (xs : List V) (es : Pairs V) (B : Rat),
    X = vertices u v xs ∧ es.Sublist (steps u v xs) ∧
    (∀ e ∈ steps u v xs, load ds e ≤ d e.1 e.2) ∧
    L = total (fun e => d e.1 e.2) (steps u v xs) ∧ C = total (common X) ds ∧
    U = total (separation u v) ds ∧ Ω = slack d ds u v xs ∧ Ωi = inside d ds es ∧
    Control d ds u v xs es B ∧ 0 ≤ B ∧ 2*B + 24*time + change ≤ δ

theorem Adjusted.spec {I : Instance V} {rows : V → List (Atom V)} {X : Region V}
    {L C U Ω Ωi time change δ : Rat} (data : Adjusted I rows X L C U Ω Ωi time change δ) :
    L = 2*priceOn I rows X - 2*C - U + Ω ∧ 2*(U - (Ω - Ωi)) + 24*time + change ≤ δ := by
  obtain ⟨d,u,v,xs,es,B,x,sub,valid,le,ce,ue,oe,ie,control,_,budget⟩ := data
  have c : Computed I rows X L C U Ω Ωi := ⟨d,u,v,xs,es,x,sub,valid,le,ce,ue,oe,ie⟩
  refine ⟨c.spec.1,?_⟩
  rcases control with small | ⟨outs,ls,allow,T,H,ρ,φ,ψ,r,m,split,geometry,maximal,full,height,win,usable,cap⟩
  · have := c.spec.2
    grind
  · have := maximal_bound sub split geometry.dominated maximal (loss := 6*ρ) (by grind) win usable
    grind

end
end Orienteering.Prune.Path
