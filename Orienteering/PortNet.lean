import Orienteering.FractionalCost

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

/-- A separate key for each arc occurrence keeps parallel copies
distinct. Endpoints may be vertices, or ports of contracted sets. -/
def net (ends : E → V × V) (es : List E) (w : E → Rat) (v : V) :=
  total (fun e => w e * divergence v (ends e)) es

def Whole (z : Rat) := ∃ a : Int, z = (a : Rat)

theorem Whole.zero : Whole 0 := ⟨0,rfl⟩
theorem Whole.one : Whole 1 := ⟨1,rfl⟩

theorem Whole.add (p : Whole t) (q : Whole s) : Whole (t+s) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a+b,(Rat.intCast_add ..).symm⟩

theorem Whole.sub (p : Whole t) (q : Whole s) : Whole (t-s) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a-b,(Rat.intCast_sub ..).symm⟩

theorem Whole.mul (p : Whole t) (q : Whole s) : Whole (t*s) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  exact ⟨a*b,(Rat.intCast_mul ..).symm⟩

theorem Whole.unit (h : Whole t) (lo : 0 ≤ t) (hi : t ≤ 1) : t = 0 ∨ t = 1 := by
  obtain ⟨a,rfl⟩ := h
  have l : (0 : Int) ≤ a := Rat.intCast_le_intCast.mp lo
  have r : a ≤ (1 : Int) := Rat.intCast_le_intCast.mp hi
  rcases (show a = 0 ∨ a = 1 by omega) with eq | eq
  · subst a; exact Or.inl rfl
  subst a; exact Or.inr rfl

section
omit [DecidableEq E]

omit [DecidableEq V] in
theorem Whole.total (h : ∀ e ∈ es, Whole (w e)) : Whole (DP.total w es) := by
  induction es with
  | nil => exact .zero
  | cons e es ih =>
    obtain ⟨t,r⟩ := List.forall_mem_cons.mp h
    exact t.add (ih r)

theorem integral_incidence (v : V) (e : V × V) : Whole (divergence v e) := by
  unfold divergence
  exact Whole.sub (by split <;> first | exact .one | exact .zero) (by split <;> first | exact .one | exact .zero)

def identify (u v z : V) := if z = v then u else z

def contract (ends : E → V × V) (u v : V) (e : E) :=
  let p := ends e
  (identify u v p.1,identify u v p.2)

theorem contract_net (ends : E → V × V) (es : List E) (w : E → Rat) (ne : u ≠ v) (x : V) :
    net (contract ends u v) es w x =
      if x = v then 0 else if x = u then net ends es w u + net ends es w v else net ends es w x := by
  induction es with
  | nil => simp only [net,total]; split <;> (try split) <;> grind
  | cons e es ih =>
    unfold net at ih ⊢
    simp only [total]
    have step : divergence x (contract ends u v e) =
        if x = v then 0 else if x = u then divergence u (ends e) + divergence v (ends e)
        else divergence x (ends e) := by
      simp only [divergence,contract,identify]
      grind
    rw [step]
    split <;> (try split) <;> grind

theorem net_same (ends : E → V × V) (eq : ∀ e ∈ es, w e = d e) (x : V) :
    net ends es w x = net ends es d x :=
  congr_total _ (fun e m => by rw [eq _ m])

theorem net_add (ends : E → V × V) (es : List E) (w d : E → Rat) (t : Rat) (x : V) :
    net ends es (fun e => w e + t*d e) x = net ends es w x + t * net ends es d x := by
  unfold net
  induction es with
  | nil => simp only [total]; grind
  | cons e es ih => simp only [total]; grind

end

end Orienteering.Discount
