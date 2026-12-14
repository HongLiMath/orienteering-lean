import Orienteering.CarveScan

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


theorem pieces_path (p : Pieces x y qs es) : Trail x y es := by
  induction p with
  | base u => exact u
  | step _ u v ih => exact (ih.append u).append v


theorem tagged_sample (p : Trail x y (ts.map edge)) (short : ∀ a ∈ ts, Short I g n a) :
    Tagged (chain x (ts.flatMap Trip.arcs)) ts := by
  induction ts generalizing x with
  | nil => simp [Tagged]
  | cons a ts ih =>
    obtain ⟨rfl,tail⟩ := tail_trail p
    rw [List.flatMap_cons]
    have move := chain_right (short a (.head _)).trace (ts.flatMap Trip.arcs)
    intro t m
    rcases List.mem_cons.mp m with eq|mt
    · subst t
      exact ⟨.head _,move.subset (.head _)⟩
    obtain ⟨l,r⟩ := ih tail (fun _ m => short _ (.tail _ m)) _ mt
    exact ⟨move.subset l,move.subset r⟩

theorem Sampled.tagged (s : Sampled I g n x y es ts) : Tagged (chain x es) ts := by
  rw [← s.exactPath]
  exact tagged_sample s.path s.small

variable [DecidableEq V]

structure Directed (I : Instance V) (g : Rat) (n k : Nat)
    (x y : V) (qs es : List (V × V)) (pieces : List (List (Trip V))) : Prop where
  paths : ∀ ts ∈ pieces, ∃ x y, Trail x y (ts.map edge)
  short : ∀ t ∈ pieces.flatten, Short I g n t
  tags : Tagged (chain x es) pieces.flatten
  count : pieces.length = 2*qs.length+1
  size : pieces.flatten.length ≤ pieces.length*k
  net : ∀ v, total (divergence v) (pieces.flatten.map edge) = total (divergence v) (requests x y qs)
  cost : ∀ f : V × V → Rat, (∀ u v, f (u,v) = f (v,u)) →
    total f (pieces.flatten.flatMap Trip.arcs) = total f es

theorem Directed.base (s : Sampled I g n x y es ts) (le : ts.length ≤ K) :
    Directed I g n K x y [] es [ts] := by
  constructor
  · intro t m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,s.path⟩
  · simpa using s.small
  · simpa using s.tagged
  · rfl
  · simpa using le
  · intro v
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,s.path.net,requests,total,
      Rat.add_zero]
  intro f _
  simp [s.exactPath]

theorem Directed.step {u v : V} {mid tail : List (V × V)}
    (d : Directed I g n K x u qs es pieces)
    (pt : Trail x u es) (pm : Trail u v mid)
    (out : Sampled I g n v y tail us) (rev : Sampled I g n v u (backwards mid) ts)
    (le : us.length ≤ K) (lt : ts.length ≤ K) :
    Directed I g n K x y ((u,v)::qs) (es++mid++tail) (us::ts::pieces) := by
  constructor
  · intro t m
    simp only [List.mem_cons] at m
    rcases m with p|p|p
    · subst t; exact ⟨_,_,out.path⟩
    · subst t; exact ⟨_,_,rev.path⟩
    exact d.paths _ p
  · intro t m
    simp only [List.flatten_cons,List.mem_append] at m
    rcases m with p|p|p
    · exact out.small _ p
    · exact rev.small _ p
    exact d.short _ p
  · intro t mt
    have one := chain_left x (es++mid) tail
    have left := (chain_left x es mid).trans one
    have middle := (chain_right pt mid).trans one
    have right := chain_right (pt.append pm) tail
    simp only [List.flatten_cons,List.mem_append] at mt
    rcases mt with h|h|h
    · obtain ⟨l,r⟩ := out.tagged _ h
      exact ⟨right.subset l,right.subset r⟩
    · have tag := rev.tagged _ h
      rw [chain_rev pm,List.mem_reverse,List.mem_reverse] at tag
      exact ⟨middle.subset tag.1,middle.subset tag.2⟩
    obtain ⟨l,r⟩ := d.tags _ h
    exact ⟨left.subset l,left.subset r⟩
  · rw [List.length_cons,List.length_cons,List.length_cons,d.count]
    omega
  · have := d.size
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega
  · intro w
    simp only [List.flatten_cons,List.map_append,total_append,d.net,out.path.net,rev.path.net,
      requests,total]
  intro f sym
  simp only [List.flatten_cons,List.flatMap_append,total_append,d.cost f sym,out.exactPath,
    rev.exactPath,backwards_sum f sym]
  grind

theorem directed (gp : 0 ≤ g) (p : Pieces x y qs es)
    (tiny : Tiny I g es) (sp : Sparse I g K (chain x es)) (len : es.length ≤ n) :
    ∃ ps, Directed I g n K x y qs es ps := by
  induction p with
  | base t =>
    obtain ⟨ts,size,ok⟩ := sample_piece gp t tiny sp len
    exact ⟨_,Directed.base ok size⟩
  | @step u v y qs es mid tail left m r ih =>
    rw [List.length_append,List.length_append] at len
    have p := pieces_path left
    have whole := sp.sub (chain_left x (es++mid) tail)
    have first := whole.sub (chain_left x es mid)
    have second := (whole.sub (chain_right p mid)).rev
    rw [← chain_rev m] at second
    have last := sp.sub (chain_right (p.append m) tail)
    have inner : Tiny I g (es++mid) := fun e h => tiny e (List.mem_append.mpr (.inl h))
    have back : Tiny I g mid := fun e h => inner e (List.mem_append.mpr (.inr h))
    obtain ⟨ps,ok⟩ := ih (fun e h => inner e (List.mem_append.mpr (.inl h))) first (by omega)
    obtain ⟨ts,lt,rev⟩ := sample_piece gp m.reverse back.rev second (n := n)
      (by simp only [backwards,List.length_map,List.length_reverse]; omega)
    obtain ⟨us,le,out⟩ := sample_piece gp r
      (fun e h => tiny e (List.mem_append.mpr (.inr h))) last (n := n) (by omega)
    exact ⟨_,ok.step p m out rev le lt⟩

end Orienteering.Discount.Carve
