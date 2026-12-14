import Orienteering.BinaryFlowConfig

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}
variable {cfg cfg' : Config V E} {post : Discount.State V E}

def external (edges : E → V × V) (z : Charge V) (e : E) :=
  !(decide ((edges e).1 ∈ z.members) && decide ((edges e).2 ∈ z.members))

def shrink (T : Tables V) (edges : E → V × V) (cfg : Config V E) (z : Charge V) :=
  Config.mk (cfg.arcs.filter (external edges z)) (cfg.active.filter (keep T z))
    (z :: cfg.top.filter (keep T z)) cfg.values

def shrinkCost (k n : Nat) := (n+n+n+1)*(k+1)*(12*(k+1)*(k+1)+16)

theorem Aligned.shrink_spec (a : Aligned k n b cfg state) (u : Data k T I B)
    (edges : E → V × V) (p : Matches k b z s) :
    Aligned k n b (shrink T edges cfg z) (Discount.State.shrink I edges state s) := by
  have eq : external edges z = Discount.external edges s := by
    funext e
    simp only [external,Discount.external,flag_bit p.mask]
  simp only [shrink,Discount.State.shrink,eq,a.arcs,Discount.outer]
  exact ⟨rfl,keep_spec u p a.active,.cons p (keep_spec u p a.top),
    Nat.le_trans (List.length_filter_le ..) a.count,a.short,
    fun e m => a.rep e (List.mem_filter.mp m).1⟩

theorem top_step (t : Discount.State.next I edges f state = some post) :
    post.top.length ≤ state.top.length+1 := by
  unfold Discount.State.next at t
  split at t
  · cases t
    exact Nat.succ_le_succ (List.length_filter_le ..)
  · obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp t
    exact Nat.le_succ _
end Rounding

end Flow

end Orienteering.Binary
