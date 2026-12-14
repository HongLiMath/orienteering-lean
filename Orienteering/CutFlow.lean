import Orienteering.Pivot

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

omit [DecidableEq E]

def bit (a : Bool) : Rat := if a then 1 else 0
def flux (ends : E → V × V) (es : List E) (w : E → Rat) (m : V → Bool) :=
  total (fun e => w e * (bit (m (ends e).1) - bit (m (ends e).2))) es

theorem cover_ports (ends : E → V × V) (es : List E) :
    ∃ xs : List V, xs.Nodup ∧ ∀ e ∈ es, (ends e).1 ∈ xs ∧ (ends e).2 ∈ xs := by
  have add (x : V) (ys : List V) (nd : ys.Nodup) :
      ∃ xs : List V, xs.Nodup ∧ x ∈ xs ∧ ys ⊆ xs := by
    by_cases m : x ∈ ys
    · exact ⟨ys,nd,m,fun _ h => h⟩
    exact ⟨x :: ys,List.nodup_cons.mpr ⟨m,nd⟩,List.mem_cons_self,fun _ h => List.mem_cons_of_mem _ h⟩
  induction es with
  | nil => exact ⟨[],by simp⟩
  | cons e es ih =>
    obtain ⟨xs,nd,has⟩ := ih
    obtain ⟨ys,dy,me,sy⟩ := add (ends e).1 xs nd
    obtain ⟨zs,dz,ne,sz⟩ := add (ends e).2 ys dy
    refine ⟨zs,dz,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨⟨sz me,ne⟩,fun a h => ⟨sz (sy (has _ h).1), sz (sy (has _ h).2)⟩⟩

theorem flux_net {xs : List V} (nd : xs.Nodup)
    (has : ∀ e ∈ es, (ends e).1 ∈ xs ∧ (ends e).2 ∈ xs) (w : E → Rat) (m : V → Bool) :
    flux ends es w m = total (fun x => bit (m x) * net ends es w x) xs := by
  have one (e : E) (mem : e ∈ es) : w e * (bit (m (ends e).1) - bit (m (ends e).2)) =
      total (fun x => bit (m x) * (w e * divergence x (ends e))) xs := by
    have eq := congr_total xs (f := fun x => bit (m x) * (w e * divergence x (ends e)))
      (g := fun x => (if x = (ends e).1 then w e * bit (m x) else 0) -
        (if x = (ends e).2 then w e * bit (m x) else 0))
      (fun x _ => by unfold divergence; grind)
    rw [eq,Prune.sum_sub,single_sum nd (ends e).1,single_sum nd (ends e).2,
      if_pos (has _ mem).1,if_pos (has _ mem).2]
    grind
  unfold flux
  rw [congr_total es one,swap es xs (fun e x => bit (m x) * (w e * divergence x (ends e)))]
  exact congr_total xs (fun x _ => total_scale es _ _)

theorem flux_eq (h : ∀ x, net ends es w x = net ends es d x) (m : V → Bool) :
    flux ends es w m = flux ends es d m := by
  obtain ⟨xs,nd,has⟩ := cover_ports ends es
  rw [flux_net nd has,flux_net nd has]
  exact congr_total _ (fun x _ => by rw [h])

end Orienteering.Discount
