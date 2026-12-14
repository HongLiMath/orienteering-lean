import Orienteering.BandSpliceList

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

/-- The high endpoint can use a different multiplier, different paths,
and a different completion. Only the set on which it earned its reward
is needed. No monotonicity of the intermediate rewards is assumed. -/
theorem cross
    (par : Euler.Parity x y (es ++ (u,z)::ds))
    (paths : Anchored J A (es ++ (u,z)::ds) anchors)
    (fixed : A x) (incl : ∀ z, A z = true → z ∈ route x y xs)
    (pos : 0 ≤ lam)
    (ledger : Ledger J A lam (Growth.run J A lam).periods (Growth.run J A lam).last rows)
    (lo : value J (Growth.Completion.keep J (es ++ (u,z)::ds) (Growth.run J A lam).periods) < r)
    (hi : r ≤ value J zs)
    (cover : ∀ w ∈ zs, (A w = true ∨ onPath (es ++ (u,z)::ds) w) ∨ w ∈ vs) :
    let fs := (Growth.run J A lam).periods
    ∃ pair ∈ edits ds z es u vs, ∃ w ∈ step J x y A lam pair.1 pair.2,
      r ≤ reward J x y w ∧
      length J x y w ≤ 2*length J x y xs + 4*lam*(r - reward J x y xs) +
        surcharge J rows fs x y xs + charge J fs anchors pair.1 := by
  intro fs
  have hist := (record J A pos).1
  have span := Growth.connected J pos fixed
  induction vs generalizing es u with
  | nil =>
    have sub : zs ⊆ Growth.Completion.keep J (es ++ (u,z)::ds) fs := by
      intro w mw
      have d := pruned hist (es ++ (u,z)::ds)
      rcases cover w mw with (a|h)|m
      · exact d.fixed a
      · exact d.used h
      contradiction
    exact False.elim (Rat.not_le.mpr lo (Rat.le_trans hi (value_mono J fun _ m => sub m)))
  | cons v vs ih =>
    have p' := splice J A es ds u v z
    rw [edits]
    by_cases now : r ≤ value J (promoted J (es ++ (u,z)::ds)
        (es ++ (u,v)::(v,z)::ds) fs)
    · obtain ⟨w,mem,re,le⟩ := pick_step p' par paths fixed incl pos ledger lo now
      refine ⟨_,.head _,w,mem,re,?_⟩
      change length J x y w ≤ _ + charge J fs anchors (es ++ (u,z)::ds)
      unfold charge
      change length J x y w ≤ 2*length J x y xs + 4*lam*(r - reward J x y xs) +
        surcharge J rows fs x y xs + total (metric J) (es ++ (u,z)::ds) -
          4*prices fs (unit (es ++ (u,z)::ds) anchors) at le
      grind
    have next : value J (Growth.Completion.keep J (es ++ (u,v)::(v,z)::ds) fs) < r := by
      have b : value J (Growth.Completion.keep J (es ++ (u,v)::(v,z)::ds) fs) ≤
          value J (promoted J (es ++ (u,z)::ds) (es ++ (u,v)::(v,z)::ds) fs) :=
        p'.upper hist fixed span
      grind
    have eq : es ++ [(u,v)] ++ (v,z)::ds = es ++ (u,v)::(v,z)::ds := by simp
    have all : ∀ w ∈ zs, (A w = true ∨ onPath (es ++ (u,v)::(v,z)::ds) w) ∨ w ∈ vs := by
      intro w mw
      rw [p'.pins]
      specialize cover w mw
      rw [List.mem_cons] at cover
      exact or_assoc.mpr cover
    obtain ⟨pair,m,part⟩ := ih (es:=es ++ [(u,v)]) (u:=v)
      (by rw [eq]; exact parity par v) (by rw [eq]; exact splice_anchored paths v)
      (by rw [eq]; exact next) (by rw [eq]; exact all)
    exact ⟨pair,.tail _ m,part⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
