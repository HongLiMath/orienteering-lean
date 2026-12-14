import Orienteering.BandSpliceCross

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

/-- Start with two parallel copies of an edge. Subdivide the second
copy to trace a closed walk based at the chosen terminal. -/
def loop (H : Pairs V) (u : V) : List V → List (Pairs V × Pairs V)
  | [] => []
  | v::vs => (H,extend H u v) :: edits [] v (H ++ [(u,v)]) u vs

def detour (J : Instance V) (u : V) : List V → Rat
  | [] => 0
  | v::vs => J.d u v + length J u v vs

theorem loop_size (J : Instance V) (fixed : A x) (base : A u) (pos : 0 ≤ lam)
    (y : V) (H : Pairs V) (vs : List V) :
    (walks J x y A lam (loop H u vs)).length ≤ vs.length * J.vertices.length := by
  cases vs with
  | nil => simp [walks,loop]
  | cons v vs =>
    have a := step_size (extend_insert (H:=H) J (.inl base) v) fixed pos y
    have b := walks_size J fixed pos y [] (H ++ [(u,v)]) v u vs
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Nat.le_of_eq (List.length_append (as := step J x y A lam H (extend H u v))
      (bs := walks J x y A lam (edits [] v (H ++ [(u,v)]) u vs)))) (Nat.add_le_add a b)

theorem loop_charge (hist : History J A lam fs s) (paths : Anchored J A H anchors)
    (base : A u) (rep : ∃ a ∈ anchors, A a ∧ (seed J H).name u = (seed J H).name a)
    {F G : Pairs V} (m : (F,G) ∈ loop H u vs) :
    charge J fs anchors F ≤ charge J fs anchors H + detour J u vs := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [loop,List.mem_cons] at m
    rcases m with a|a
    · have eq := (Prod.mk.inj a).1
      subst F
      rw [detour]
      have := J.nonneg u v
      have := direct_le J u v vs
      grind
    have p := extend_insert (H:=H) J (.inl base) v
    have credit := p.price hist paths
    have conn := extend_anchored paths rep (.inl base) v
    have bill := charge_le hist (u:=u) (z:=v) (es:=H ++ [(u,v)]) (ds:=[]) conn a
    change charge J fs anchors F ≤ charge J fs anchors (extend H u v) + excess J u v vs at bill
    unfold charge at bill ⊢
    unfold excess at bill
    rw [detour]
    simp only [Virtual.extend,total_append,total,metric,Rat.add_zero] at bill credit
    grind

theorem closed_cross (par : Euler.Parity x y H) (paths : Anchored J A H anchors)
    (fixed : A x) (base : A u)
    (rep : ∃ a ∈ anchors, A a ∧ (seed J H).name u = (seed J H).name a)
    (incl : ∀ z, A z = true → z ∈ route x y xs)
    (pos : 0 ≤ lam)
    (ledger : Ledger J A lam (Growth.run J A lam).periods (Growth.run J A lam).last rows)
    (lo : value J (Growth.Completion.keep J H (Growth.run J A lam).periods) < r)
    (hi : r ≤ value J zs)
    (cover : ∀ w ∈ zs, (A w = true ∨ onPath H w) ∨ w ∈ vs) :
    let fs := (Growth.run J A lam).periods
    ∃ pair ∈ loop H u vs, ∃ w ∈ step J x y A lam pair.1 pair.2,
      r ≤ reward J x y w ∧ length J x y w ≤ 2*length J x y xs +
        4*lam*(r - reward J x y xs) + surcharge J rows fs x y xs + charge J fs anchors pair.1 := by
  intro fs
  have hist := (record J A pos).1
  cases vs with
  | nil =>
    have sub : zs ⊆ Growth.Completion.keep J H fs := by
      intro w mw
      have d := pruned hist H
      rcases cover w mw with (a|h)|m
      · exact d.fixed a
      · exact d.used h
      contradiction
    exact False.elim (Rat.not_le.mpr lo (Rat.le_trans hi (value_mono J fun _ m => sub m)))
  | cons v vs =>
    rw [loop]
    have p' := extend_insert (H:=H) J (.inl base) v
    by_cases now : r ≤ value J (promoted J H (extend H u v) fs)
    · obtain ⟨w,mem,re,le⟩ := pick_step p' par paths fixed incl pos ledger lo now
      refine ⟨_,.head _,w,mem,re,?_⟩
      change length J x y w ≤ _ + charge J fs anchors H
      unfold charge
      change length J x y w ≤ 2*length J x y xs + 4*lam*(r - reward J x y xs) +
        surcharge J rows fs x y xs + total (metric J) H - 4*prices fs (unit H anchors) at le
      grind
    have next : value J (Growth.Completion.keep J (extend H u v) fs) < r := by
      have b : value J (Growth.Completion.keep J (extend H u v) fs) ≤
          value J (promoted J H (extend H u v) fs) :=
        p'.upper hist fixed (Growth.connected J pos fixed)
      grind
    have all : ∀ w ∈ zs, (A w = true ∨ onPath (extend H u v) w) ∨ w ∈ vs := by
      intro w mw
      rw [p'.pins]
      specialize cover w mw
      rw [List.mem_cons] at cover
      exact or_assoc.mpr cover
    obtain ⟨pair,m,part⟩ := cross (es:=H ++ [(u,v)]) (ds:=[]) (u:=u) (z:=v)
      (Euler.double par [(u,v)]) (extend_anchored paths rep (.inl base) v)
      fixed incl pos ledger next hi all
    exact ⟨pair,.tail _ m,part⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
