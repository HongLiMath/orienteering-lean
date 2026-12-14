import Orienteering.BandIntact

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {zs : List V}

theorem sides (nn : 0 ≤ t) (root : mask I p zs t x)
    (kept : mask I p zs t z) (mem : z ∈ zs)
    (ok : ∀ e ∈ es, legal (project I p x zs t) zs t e) :
    let q := project I p x zs t
    let J := common I p x zs t nn
    Gap.Band J es q z (left q z t) t ∧
    Gap.Band J es (fun v => -q v) z (left (fun v => -q v) z t) t := by
  intro q J
  have pass (u v : V) (m : (u,v) ∈ es ∨ (v,u) ∈ es) : allowed q z t (u,v) := by
    rcases m with m|m
    · exact legal_iff.mp (ok (u,v) m) z mem
    rw [swap]; exact legal_iff.mp (ok (v,u) m) z mem
  refine ⟨⟨by simp [left],?_,?_⟩,⟨by simp [left],?_,?_⟩⟩
  · intro u v m h
    have := pass u v m
    simp only [allowed,decide_eq_true_eq] at this
    grind
  · intro v l r
    exact near_each nn root kept mem (decide_eq_true ⟨l,r⟩)
  · intro u v m h
    have := pass u v m
    simp only [allowed,decide_eq_true_eq] at this
    grind
  intro v l r
  have mid : close q z t v := decide_eq_true ⟨by grind,by grind⟩
  exact near_each nn root kept mem mid

variable [DecidableEq V]

/-- At the outer endpoints use the singleton option in Gap.Portal.
Every internal side uses the whole half-line through its boundary. -/
def slot (q : V → Rat) (x y : V) (t : Rat) (g : V × V) : Gap.Slot V :=
  ⟨g.1,g.2,if g.1 = x then (fun v => decide (v = x)) else left q g.1 t,
    if g.2 = y then (fun v => decide (v = y)) else left (fun v => -q v) g.2 t⟩

def feeL (x : V) (t : Rat) (g : Gap.Slot V) := if g.l = x then 0 else 505*t
def feeR (y : V) (t : Rat) (g : Gap.Slot V) := if g.r = y then 0 else 505*t

end Orienteering.Discount.Carve.Band.Boundary
