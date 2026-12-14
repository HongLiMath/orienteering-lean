import Orienteering.CarveReady

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}


def cash (B K : Nat) := B + 4*B*K
def stock (g : Rat) (base : V → Bool) (B K : Nat) : Scheme V :=
  ⟨g,base,4*B,4*cash B K⟩

omit [DecidableEq V] in
theorem stock_share {B : Nat} {z c b : Rat} (earn : g ≤ b)
    (a : z ≤ (B:Rat)*g) (d : c ≤ (B:Rat)*g) :
    2*z+2*c ≤ ((4*B:Nat):Rat)*b := by
  have le := Rat.mul_le_mul_of_nonneg_left earn (Rat.natCast_nonneg (a := B))
  rw [Rat.natCast_mul]
  grind

omit [DecidableEq V] in
theorem cash_enough (B K : Nat) (g : Rat) :
    (B:Rat)*g + ((4*B:Nat):Rat)*((K:Rat)*g) = (cash B K:Rat)*g := by
  rw [cash,Rat.natCast_add,Rat.natCast_mul (4*B) K,Rat.add_mul,Rat.mul_assoc]

variable {B : Nat} {f : Region V} {layout : Layout V}
    {ceiling : Rat}

structure Funded (I : Instance V) (layout : Layout V) (η limit α ceiling g : Rat)
    (B p₀ : Nat) : Prop where
  ask : ceiling ≤ (B:Rat)*g
  base : directCost I layout η limit 0 p₀ ≤ (B:Rat)*g
  full : directCost I layout η limit α p₀ ≤ (B:Rat)*g

omit [DecidableEq V] in
theorem cash_le (gp : 0 < g) (B K : Nat) : (B:Rat)*g ≤ (cash B K:Rat)*g :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _))
    (Rat.le_of_lt gp)

theorem WindowData.cover (w : WindowData f x y xs qs g α κ b n M Z P A gs links walks)
    (gp : 0 < g) (ratio : κ = (K:Rat)*g)
    (edge : 2*g+4*f.t+2*(b+f.t)+4*(b+f.t) ≤ κ)
    (earn : g ≤ 2*g-2*(b+f.t)-4*(b+f.t))
    (fund : Funded f.J (oneLayout x y gs links qs) η limit α ceiling g B p₀) :
    Cover f.J A (stock g f.base B K) f.t κ Z (oneLayout x y gs links qs) η limit p₀
      (fun v => f.base v) P ceiling ((cash B K:Rat)*g) := by
  refine ⟨gp,Nat.mul_le_mul_left 4 (Nat.le_add_right _ _),⟨b+f.t,b+f.t,?_,?_,edge,?_,?_⟩,?_⟩
  · exact f.sites w.nets w.start w.roots w.anchor w.room.2.1
  · exact f.neighborhood w.nets w.start w.room.2.2
  · exact stock_share earn fund.ask fund.base
  · exact stock_share earn (Rat.le_trans fund.ask (cash_le gp B K)) Rat.le_refl
  rw [← cash_enough,ratio]
  have := fund.base
  simp only [stock]
  grind

end Orienteering.Discount.Carve
