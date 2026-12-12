import InfiniteCM.Grid
import Mathlib.Order.Zorn

/-!
# Keeping a thin boundary at every incomplete square

An edge touches a square if at least one of its three coordinates belongs
to it. For an unfinished square every edge must touch it, and there is at
most one edge in each output row or column at or beyond its boundary.
These conditional requirements are preserved by unions of chains.
-/

namespace InfiniteCM.Frontier
open Cardinal Function Set
universe u
variable {I L G T : Type u} {M N : Set (Edge I L G)}
  [Group G] {P : L → I → Option G}

def Covered (M : Set (Edge I L G)) (D : Set (Cell I L G)) : Prop :=
  D ⊆ (fun e => e.1) '' M ∧ D ⊆ (fun e => e.2.1) '' M ∧ D ⊆ (fun e => e.2.2) '' M

def Touch (M : Set (Edge I L G)) (D : Set (Cell I L G)) : Prop :=
  ∀ e ∈ M, e.1 ∈ D ∨ e.2.1 ∈ D ∨ e.2.2 ∈ D

omit [Group G] in
theorem Covered.mono {D : Set (Cell I L G)} (h : Covered M D) (hs : M ⊆ N) : Covered N D :=
  ⟨h.1.trans (image_mono hs), h.2.1.trans (image_mono hs), h.2.2.trans (image_mono hs)⟩

theorem small [Infinite I] (m : Matching P M)
    {D : Set (Cell I L G)} (sd : #D < #I) (ht : Touch M D) : #M < #I := by
  let part (f : Edge I L G → Cell I L G) := {e ∈ M | f e ∈ D}
  have bound (f : Edge I L G → Cell I L G) (hi : InjOn f M) : #(part f) < #I := by
    rw [← mk_image_eq_of_injOn f (part f) (hi.mono (fun _ h => h.1))]
    exact lt_of_le_of_lt (mk_le_mk_of_subset (image_subset_iff.mpr fun _ h => h.2)) sd
  have a : InjOn (fun e => e.1) M :=
    fun _ he _ hd eq => (m.2 _ he _ hd).resolve_right fun h => h.1 eq
  have b : InjOn (fun e => e.2.1) M :=
    fun _ he _ hd eq => (m.2 _ he _ hd).resolve_right fun h => h.2.1 eq
  have c : InjOn (fun e => e.2.2) M :=
    fun _ he _ hd eq => (m.2 _ he _ hd).resolve_right fun h => h.2.2 eq
  have ss : M ⊆ part (·.1) ∪ (part (·.2.1) ∪ part (·.2.2)) := by
    intro e he
    rcases ht e he with h | h | h
    · exact .inl ⟨he,h⟩
    · exact .inr (.inl ⟨he,h⟩)
    · exact .inr (.inr ⟨he,h⟩)
  apply lt_of_le_of_lt ((mk_le_mk_of_subset ss).trans (mk_union_le _ _))
  exact Cardinal.add_lt_of_lt (aleph0_le_mk I) (bound _ a)
    (lt_of_le_of_lt (mk_union_le _ _) (Cardinal.add_lt_of_lt (aleph0_le_mk I)
      (bound _ b) (bound _ c)))

theorem solution (m : Matching P M) (h : Covered M univ) : Solvable P := by
  have ex (x : Cell I L G) : ∃ e ∈ M, e.1 = x := h.1 (mem_univ x)
  choose e he hrow using ex
  refine ⟨fun x => (e x).2.1, fun x => (e x).2.2, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro x y eq
    have same := (m.2 _ (he x) _ (he y)).resolve_right fun hh => hh.2.1 eq
    exact (hrow x).symm.trans ((congrArg Prod.fst same).trans (hrow y))
  · intro y
    obtain ⟨d, hd, rfl⟩ := h.2.1 (mem_univ y)
    exact ⟨d.1, congrArg (fun w => w.2.1)
      ((m.2 _ (he d.1) _ hd).resolve_right fun hh => hh.1 (hrow _))⟩
  · intro x y eq
    have same := (m.2 _ (he x) _ (he y)).resolve_right fun hh => hh.2.2 eq
    exact (hrow x).symm.trans ((congrArg Prod.fst same).trans (hrow y))
  · intro z
    obtain ⟨d, hd, rfl⟩ := h.2.2 (mem_univ z)
    exact ⟨d.1, congrArg (fun w => w.2.2)
      ((m.2 _ (he d.1) _ hd).resolve_right fun hh => hh.1 (hrow _))⟩
  · intro x
    have he' := m.1 _ (he x)
    rw [hrow] at he'
    exact he'

variable [LinearOrder T] (a : I ≃ T) (b : L ≃ T)

def square (t : T) : Set (Cell I L G) := {x | a x.1 ≤ t ∧ b x.2.2 ≤ t}

def Thin (P : L → I → Option G) (M : Set (Edge I L G)) : Prop :=
  Matching P M ∧ ∀ t, ¬ Covered M (square a b t) →
    Touch M (square a b t) ∧
    (∀ i, t ≤ a i → Sparse M (fun e => e.2.2.1 = i)) ∧
    (∀ l, t ≤ b l → Sparse M (fun e => e.2.2.2.2 = l))

theorem thin_max (P : L → I → Option G) :
    ∃ M, Thin a b P M ∧ ∀ N, Thin a b P N → M ⊆ N → N ⊆ M := by
  suffices ∃ M, Maximal (Thin a b P) M by
    obtain ⟨M, h, h'⟩ := this
    exact ⟨M, h, fun _ hn hs => h' hn hs⟩
  apply zorn_subset {M | Thin a b P M}
  intro c hc chain
  have two {d e : Edge I L G} (hd : d ∈ ⋃₀ c) (he : e ∈ ⋃₀ c) :
      ∃ m ∈ c, d ∈ m ∧ e ∈ m := by
    obtain ⟨u, hu, hdu⟩ := mem_sUnion.mp hd
    obtain ⟨v, hv, hev⟩ := mem_sUnion.mp he
    obtain ⟨w, hw, uw, vw⟩ := chain.directedOn u hu v hv
    exact ⟨w, hw, uw hdu, vw hev⟩
  have sub : ∀ m ∈ c, m ⊆ ⋃₀ c := fun _ hm => subset_sUnion_of_mem hm
  refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, sub⟩
  · intro e he
    obtain ⟨m, hm, em⟩ := mem_sUnion.mp he
    exact (hc hm).1.1 _ em
  · intro e he d hd
    obtain ⟨m, hm, em, dm⟩ := two he hd
    exact (hc hm).1.2 _ em _ dm
  · intro t ht
    have good (m) (hm : m ∈ c) := (hc hm).2 t (fun h => ht (h.mono (sub m hm)))
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨m, hm, em⟩ := mem_sUnion.mp he
      exact (good m hm).1 _ em
    · intro i hi e he d hd
      obtain ⟨m, hm, em, dm⟩ := two he hd
      exact (good m hm).2.1 i hi _ em _ dm
    · intro l hl e he d hd
      obtain ⟨m, hm, em, dm⟩ := two he hd
      exact (good m hm).2.2 l hl _ em _ dm

omit [Group G] in
theorem square_small [Infinite I] (hg : #G < #I) (t : T) (ht : #(Iic t) < #I) :
    #(square (G := G) a b t) < #I := by
  let f : square (G := G) a b t → Iic t × G × Iic t :=
    fun x => (⟨a x.1.1,x.2.1⟩, x.1.2.1, ⟨b x.1.2.2,x.2.2⟩)
  have inj : Injective f := by
    rintro ⟨⟨i,g,l⟩,h⟩ ⟨⟨i',g',l'⟩,h'⟩ eq
    obtain ⟨e, d⟩ := Prod.mk.inj eq
    obtain ⟨r, s⟩ := Prod.mk.inj d
    exact Subtype.ext (Prod.ext (a.injective (congrArg Subtype.val e))
      (Prod.ext r (b.injective (congrArg Subtype.val s))))
  apply lt_of_le_of_lt (mk_le_of_injective inj)
  simp only [mk_prod, lift_id]
  exact Cardinal.mul_lt_of_lt (aleph0_le_mk I) ht
    (Cardinal.mul_lt_of_lt (aleph0_le_mk I) hg ht)

theorem finish (m : Matching P M) (h : ∀ t, Covered M (square a b t)) : Solvable P := by
  have cover (x : Cell I L G) : x ∈ square a b (max (a x.1) (b x.2.2)) :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  exact solution m ⟨fun x _ => (h _).1 (cover x), fun x _ => (h _).2.1 (cover x),
    fun x _ => (h _).2.2 (cover x)⟩

end InfiniteCM.Frontier
