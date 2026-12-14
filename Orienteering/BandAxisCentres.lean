import Orienteering.BandAxisChains

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

omit [DecidableEq V] in
theorem in_pack {cs : List V} (mem : cs ∈ Carve.pack I g D H n vs) : cs ⊆ vs := by
  induction n generalizing vs with
  | zero => simp [Carve.pack] at mem
  | succ n ih =>
    cases vs with
    | nil => simp [Carve.pack] at mem
    | cons x xs =>
      rw [Carve.pack] at mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact fun _ h => (List.mem_filter.mp h).1
      exact List.Subset.trans (ih m) (fun _ h => (List.mem_filter.mp h).1)

theorem near_centre (m : j₀ ∈ (board s I w).groups) (ok : j₀.zone.allowed v) :
    ∃ z ∈ centres w.steps, I.d z v ≤ 4*s.g := by
  cases w with
  | mk aa bb ps =>
    simp only [board] at m
    induction ps with
    | nil => simp [layout,Layout.groups] at m
    | cons step ps ih =>
      cases step with
      | gap => exact ih m
      | win x plan qs =>
        rw [layout,Layout.groups] at m
        rcases List.mem_append.mp m with first | rest
        · obtain ⟨⟨ls,ml,rfl⟩,_⟩ := Carve.job_mem.mp first
          obtain ⟨z,mz,le⟩ := Carve.area_mem.mp ok
          exact ⟨z,List.mem_append.mpr (.inl (in_pack ml mz)),le⟩
        obtain ⟨z,mz,le⟩ := ih rest
        exact ⟨z,List.mem_append.mpr (.inr mz),le⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
