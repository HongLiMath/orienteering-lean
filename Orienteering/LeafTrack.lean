import Orienteering.LeafSweep

namespace Orienteering.Growth.Param

open Prune
namespace Wood
variable {V : Type} {T : Hierarchy V} {E G H : Prune.Graph V} {vs : List V}
    {U S A B F J K M L : Region V} {r x y : V}

theorem Refined.track (h : Refined T G U J vs) (live : Live T G U) (root : U r) (safe : Safe T r)
    (ux : U x) (mark : Marked T G U x) : Order (Tracks T G U x) U J vs := by
  induction h generalizing x with
  | stop => exact .stop _
  | @cut U A J xs ys a la o tail ih =>
    have first : Order (Tracks T G U x) U (rest U A) xs :=
      (in_block live root safe a la (o live)).weaken (fun _ t => t)
        (fun _ _ p => ⟨A,p,fun _ _ cx _ _ _ => ⟨x,mark a la,cx⟩⟩)
    have ax := mark a la
    have part := live.part root safe a la
    obtain ⟨p,q,e⟩ := la
    have next : Marked T G (rest U A) q :=
      fun _ b l => part.mark (fun d _ => live.rules d (T.member d) (fun _ t => t))
        e b (fun _ _ => trivial) l
    have more := ih (live.remove root safe a ⟨p,q,e⟩) ⟨root,safe a⟩
      ⟨e.1.2.1,e.1.2.2.2.1⟩ next
    apply first.thenDo
    apply more.weaken (fun _ t => t)
    intro W v sub _ step
    obtain ⟨D,d,hits⟩ := step
    refine ⟨D,⟨⟨d.live,d.inside,d.leaf,d.mark,?_⟩,d.rule,d.allMarks⟩,?_⟩
    · intro w uw wn
      by_cases aw : A w
      · exact .inl ⟨A,a,aw,fun _ z t => (sub t).2 z⟩
      · exact d.chain ⟨uw,aw⟩ wn
    · intro C c cx z wz cz
      have cq := (e.hits c ux cx ax (sub wz).1 cz (sub wz).2).2
      exact hits C (c.remove e) cq z wz cz

theorem Order.weaken_conn {P Q : Region V → V → Prop}
    (h : Order P F J vs) (sub : Prune.Sub F U) (whole : Connected G F full)
    (change : ∀ {W v}, Prune.Sub W U → Prune.Sub J W → Connected G W full → P W v →
        Q W v ∧ Leaf G W (one v)) : Order Q F J vs := by
  induction h with
  | stop => exact .stop _
  | del live step tail ih =>
    obtain ⟨new,⟨_,_,exit⟩⟩ := change sub (Steps.sub (.del live step tail.steps)) whole step
    exact .del live new (ih (fun _ t => sub t.1) (whole.remove exit) change)

theorem phase_marks {p q : V} (ref : Exit E U J p q) (same : InsideEq E G U J)
    (safe : Safe T r) (root : J r)
    (conn : Connected G J full) (base : Stable (protect T y) G J)
    (cut : Exit G U J y x) (path : Order (Tracks (off T J) G U q) F J vs)
    (sub : Prune.Sub F U) (whole : Connected G F full) : Order (Positioned T E G U J) F J vs := by
  apply path.weaken_conn sub whole
  intro W v up keep c step
  obtain ⟨D,d,hits⟩ := step
  have nv : ¬ J v := d.rule.2 d.inside
  refine ⟨?_,d.leaf⟩
  have mark : ∀ ⦃B⦄, T.rule B → Leaf G W B → B v := by
    intro B b e
    by_cases by' : B y
    · exact through_anchor conn c up keep cut root (safe b) by' e d.live nv
    · have sep := Prune.preserve keep root (T := protect T y) (fun _ t => safe t.1) conn base
        (fun _ _ _ _ z => z) (A := B) ⟨b,by'⟩ e
      exact d.allMarks ⟨b,sep⟩ e
  refine ⟨D,⟨⟨d.live,d.inside,d.leaf,fun _ b _ => mark b,?_⟩,d.rule.1,mark⟩,spans_of_track ref same up d.rule hits⟩
  intro w uw nw
  rcases d.chain uw nw with ⟨Q,q,qw,sep⟩ | k
  · exact .inl ⟨Q,q.1,qw,sep⟩
  · exact .inr k

theorem after_phase (same : InsideEq E G U J) (ju : Prune.Sub J U)
    (cover : ∀ v, U v → ¬ J v → Covered T J v)
    (path : Order (Next T E J) J K vs) : Order (Positioned T E G U J) J K vs := by
  apply path.weaken (fun _ t => t)
  intro W v wj _ step
  obtain ⟨D,d⟩ := step
  have eq : ∀ ⦃i j⦄, W i → W j → (E.edge i j ↔ G.edge i j) :=
    fun _ _ wi wj' => same (ju (wj wi)) (ju (wj wj')) (iff_of_true (wj wi) (wj wj'))
  have mark : ∀ ⦃B⦄, T.rule B → Leaf G W B → B v :=
    fun _ b e => d.allMarks b (e.transfer (fun _ _ ui uj _ _ => (eq ui uj).symm))
  refine ⟨D,⟨⟨d.live,d.inside,d.leaf.transfer (fun _ _ ui uj _ _ => eq ui uj),
    fun _ b _ => mark b,?_⟩,d.rule,mark⟩,?_⟩
  · intro z uz wz
    by_cases jz : J z
    · exact d.chain jz wz
    · obtain ⟨B,b,bz,sep⟩ := cover _ uz jz
      exact .inl ⟨B,b,bz,fun _ b' w => sep b' (wj w)⟩
  · rintro B _ _ _ ⟨z,wz,_,nz⟩
    exact (nz (wj wz)).elim

theorem Order.inherit {P Q : Region V → V → Prop} (run : Order P F K vs)
    (kept : Inherited G M F)
    (change : ∀ {W v}, Inherited G M W → P W v → Q W v ∧ Leaf G W (one v)) :
    Order Q F K vs := by
  induction run with
  | stop => exact .stop _
  | del live step _ ih =>
    obtain ⟨q,e⟩ := change kept step
    exact .del live q (ih (kept.remove e))

end Wood

end Orienteering.Growth.Param
