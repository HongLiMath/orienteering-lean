import Orienteering.PortNet

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

def put (a : E) (t : Rat) (d : E → Rat) (e : E) := if e = a then t else d e

/-- Contract nonloops in order. A loop in the quotient lifts to a
nonzero circulation supported on this prefix. -/
def cycle (ends : E → V × V) : List E → Option (E → Rat)
  | [] => none
  | a :: es =>
    let u := (ends a).1
    let v := (ends a).2
    if u = v then some (put a 1 (fun _ => 0)) else
    (cycle (contract ends u v) es).map (fun d => put a (net ends es d v) d)

theorem put_net (ends : E → V × V) (na : a ∉ es) (x : V) :
    net ends (a :: es) (put a t d) x =
      t * divergence x (ends a) + net ends es d x := by
  have eq : net ends es (put a t d) x = net ends es d x := by
    apply net_same
    intro e m
    have h : e ≠ a := fun r => na (r ▸ m)
    simp [put,h]
  change put a t d a * divergence x (ends a) + net ends es (put a t d) x = _
  rw [eq]; simp [put]

omit [DecidableEq E] in
theorem zero_net (ends : E → V × V) (es : List E) (x : V) :
    net ends es (fun _ => 0) x = 0 := by
  unfold net
  induction es <;> simp_all [total,Rat.zero_mul,Rat.zero_add]

theorem cycle_sound (nd : es.Nodup) (h : cycle ends es = some d) :
    (∀ x, net ends es d x = 0) ∧ ∃ e ∈ es, d e ≠ 0 := by
  induction es generalizing ends d with
  | nil => simp [cycle] at h
  | cons a es ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    rw [cycle] at h
    split at h
    · next loop =>
      cases h
      constructor
      · intro x
        rw [put_net ends na,zero_net]
        unfold divergence; rw [loop]; grind
      exact ⟨a,List.mem_cons_self,by simp [put]⟩
    next ne =>
      obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp h
      subst d
      obtain ⟨bal,e,m,nz⟩ := ih nd hg
      constructor
      · intro x
        rw [put_net ends na]
        have hv := bal (ends a).1
        have hx := bal x
        rw [contract_net _ _ _ ne] at hv hx
        unfold divergence
        grind
      have dif : e ≠ a := fun r => na (r ▸ m)
      exact ⟨e,List.mem_cons_of_mem _ m,by simp [put,dif,nz]⟩

end Orienteering.Discount
