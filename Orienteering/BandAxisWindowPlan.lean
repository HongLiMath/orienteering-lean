import Orienteering.BandAxisUnitBill

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}


/-- All demands of one window use one set of starts and one set
of links. Neither is chosen again when an adjacent price changes. -/
theorem window_plan (s : Carve.Scales p T E) (ep : 0 < E) (tp : 0 < T)
    (pos : 0 < R) (W M U F : Nat) (many : 0 < W) (rp : 0 < B₀)
    (tr : Trail x y es) (ne : es ≠ []) (nd : (chain x es).Nodup)
    (lim : Strip.Limited I a B₀ (chain x es))
    (sel : Band.Selection I a B₀ (chain x es) qs)
    (count : 2*qs.length+1 ≤ p)
    (fine : Tiny I (s.mesh R) es) (sp : Sparse I (s.mesh R) s.samples (chain x es)) :
    ∃ w, OneWindow (params s W M U F) I a (s.mesh R) x y qs es w s.maximum ∧
      total (metric I) w.links ≤ (amount s:Rat)*s.mesh R := by
  have len := nodup_bound _ _ nd (fun _ _ => I.complete _)
  rw [Carve.chain,List.length_cons,List.length_map] at len
  have gp := Rat.le_of_lt (s.mesh_pos pos)
  obtain ⟨parts,d⟩ := directed (n := I.vertices.length+1) gp
    (sel.pieces rp lim tr) fine sp (by omega)
  have le := s.volume _ count
  have cap : (s.cap:Rat)*s.limit R ≤ ((W*amount s:Nat):Rat)*s.mesh R := by
    have u := Nat.le_trans (room_cap s ep) (Nat.le_mul_of_pos_left _ many)
    rw [Carve.Scales.limit,← Rat.mul_assoc,← Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u) gp
  obtain ⟨w,_,fixed,paid⟩ := stable_plan d tr le s.fits s.pos gp
    (κ := s.limit R) (by rw [s.geometry]; exact Rat.le_refl) (s.limit_nn pos) cap
  have sg : 0 < s.samples := Nat.mul_pos tp s.up
  have sz := Nat.le_trans (Nat.le_mul_of_pos_right _ sg) le
  refine ⟨w,⟨fixed,ne,by omega,fun _ m => Band.ends_mem (sel.mem _ m),
    ⟨B₀,fun _ m => lim _ (sel.mem _ m) (sel.bad _ m),sel.spaced⟩,sel.bad⟩,
    per_window s ep pos count paid⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
