import InfiniteCM.Frontier
import InfiniteCM.Extend

/-!
# Equal infinite index sizes, smaller group

Close one square at a time. Process outputs in its new row excluding
the corner and then in its new column including the corner. Only then
deal with requests for the two inputs.
-/
namespace InfiniteCM
open Cardinal Function Set
universe u
namespace Frontier
variable {I L G T : Type u} [Group G] {P : L → I → Option G}
  {M N : Set (Edge I L G)} {D A : Set (Cell I L G)}

private theorem keeps {f : Edge I L G → Cell I L G} {p : Edge I L G → Prop}
    (ad : Added P M N A f) (hs : Sparse M p)
    (h : ∀ e ∈ N, p e → f e ∉ A) : Sparse N p := by
  have prev (e) (he : e ∈ N) (pe : p e) : e ∈ M :=
    (ad.2.2.1 e he).resolve_right (h e he pe)
  exact fun e he d hd pe pd => hs e (prev e he pe) d (prev d hd pd) pe pd

private theorem ztouch (ad : Added P M N A (·.2.2)) (h : Touch M D) (sub : A ⊆ D) :
    Touch N D :=
  fun e he => (ad.2.2.1 e he).elim (h e) (fun ha => .inr (.inr (sub ha)))

variable [Infinite I] [Infinite L] [LinearOrder T] (a : I ≃ T) (b : L ≃ T)

private theorem close_square (hl : #L = #I) (hg : #G < #I)
    (r : ∀ l, ∃ i, P l i ≠ none) (c : ∀ i, ∃ l, P l i ≠ none)
    (hr : Room P) (hc : Room (flipP P))
    (hm : Thin a b P M) (t : T) (st : #(Iic t) < #I)
    (gap : ¬ Covered M (square a b t))
    (prev : ∀ s, s < t → Covered M (square a b s)) :
    ∃ N, Thin a b P N ∧ M ⊆ N ∧ Covered N (square a b t) := by
  let S : Set (Cell I L G) := square a b t
  let R := {z ∈ S | a z.1 = t ∧ b z.2.2 < t}
  let C := {z ∈ S | b z.2.2 = t}
  have sr : R ⊆ S := fun _ h => h.1
  have sc : C ⊆ S := fun _ h => h.1
  have ss : #S < #I := square_small a b hg t st
  have sl {d : Cardinal.{u}} (h : d < #I) : d < #L := h.trans_eq hl.symm
  obtain ⟨ht, hrow, hcol⟩ := hm.2 t gap
  obtain ⟨M₁, ad₁⟩ := add_row hr hm.1 (small hm.1 ss ht)
    (lt_of_le_of_lt (mk_le_mk_of_subset sr) ss) (a.symm t)
    (fun _ h => a.injective (h.2.1.trans (a.apply_symm_apply t).symm))
    (hrow _ (a.apply_symm_apply _).symm.le)
  have ht₁ := ztouch ad₁ ht sr
  have col₁ (l : L) (h : t ≤ b l) : Sparse M₁ (fun e => e.2.2.2.2 = l) := by
    apply keeps ad₁ (hcol l h)
    intro e _ eq mem
    exact (not_lt_of_ge h) ((congrArg b eq).symm.trans_lt mem.2.2)
  obtain ⟨M₂, ad₂⟩ := add_col hc ad₁.1 (sl (small ad₁.1 ss ht₁))
    (sl (lt_of_le_of_lt (mk_le_mk_of_subset sc) ss)) (b.symm t)
    (fun _ h => b.injective (h.2.trans (b.apply_symm_apply t).symm))
    (col₁ _ (b.apply_symm_apply _).symm.le)
  have ht₂ := ztouch ad₂ ht₁ sc
  have z₂ : S ⊆ (fun e => e.2.2) '' M₂ := by
    intro z hz
    rcases lt_or_eq_of_le hz.2 with l | l
    · rcases lt_or_eq_of_le hz.1 with i | i
      · exact image_mono (ad₁.2.1.trans ad₂.2.1)
          ((prev _ (max_lt i l)).2.2 ⟨le_max_left _ _, le_max_right _ _⟩)
      · exact image_mono ad₂.2.1 (ad₁.2.2.2 ⟨hz, i, l⟩)
    · exact ad₂.2.2.2 ⟨hz, l⟩
  have row₂ (i : I) (h : t < a i) : Sparse M₂ (fun e => e.2.2.1 = i) := by
    have out (e : Edge I L G) (eq : e.2.2.1 = i) (mem : e.2.2 ∈ S) : False :=
      (not_le_of_gt h) ((congrArg a eq).symm.le.trans mem.1)
    exact keeps ad₂ (keeps ad₁ (hrow i h.le) (fun e _ eq m => out e eq (sr m)))
      (fun e _ eq m => out e eq (sc m))
  have col₂ (l : L) (h : t < b l) : Sparse M₂ (fun e => e.2.2.2.2 = l) := by
    apply keeps ad₂ (col₁ l h.le)
    intro e _ eq mem
    exact (not_le_of_gt h) ((congrArg b eq).symm.le.trans mem.1.2)
  obtain ⟨M₃, ad₃, col₃⟩ := add_x r ad₂.1 (sl (small ad₂.1 ss ht₂)) (sl ss)
    (b ⁻¹' Iic t) (sl (lt_of_le_of_lt (mk_preimage_of_injective b _ b.injective) st))
  have ht₃ : Touch M₃ S :=
    fun e he => (ad₃.2.2.1 e he).elim (ht₂ e) Or.inl
  have row₃ (i : I) (h : t < a i) : Sparse M₃ (fun e => e.2.2.1 = i) := by
    apply keeps ad₃ (row₂ i h)
    intro e he eq mem
    obtain ⟨_,_,mul⟩ := ad₃.1.1 e he
    have ed : e.1.1 = i := (congrArg Prod.fst mul).symm.trans eq
    exact (not_le_of_gt h) ((congrArg a ed).symm.le.trans mem.1)
  obtain ⟨N, ad₄, row₄⟩ := add_y c ad₃.1 (small ad₃.1 ss ht₃) ss
    (a ⁻¹' Iic t) (lt_of_le_of_lt (mk_preimage_of_injective a _ a.injective) st)
  have ht₄ : Touch N S :=
    fun e he => (ad₄.2.2.1 e he).elim (ht₃ e) (fun m => .inr (.inl m))
  have col₄ (l : L) (h : t < b l) : Sparse N (fun e => e.2.2.2.2 = l) := by
    apply keeps ad₄ (col₃ l (not_le_of_gt h) (col₂ l h))
    intro e he eq mem
    obtain ⟨_,_,mul⟩ := ad₄.1.1 e he
    have ed : e.2.1.2.2 = l :=
      (congrArg (fun z : Cell I L G => z.2.2) mul).symm.trans eq
    exact (not_le_of_gt h) ((congrArg b ed).symm.le.trans mem.2)
  have mn := ad₁.2.1.trans (ad₂.2.1.trans (ad₃.2.1.trans ad₄.2.1))
  have done : Covered N S := ⟨ad₃.2.2.2.trans (image_mono ad₄.2.1), ad₄.2.2.2,
    z₂.trans (image_mono (ad₃.2.1.trans ad₄.2.1))⟩
  refine ⟨N, ⟨ad₄.1, ?_⟩, mn, done⟩
  intro s h
  rcases lt_trichotomy s t with lt | eq | gt
  · exact (h ((prev s lt).mono mn)).elim
  · subst s
    exact (h done).elim
  have sub : S ⊆ square a b s := fun _ m => ⟨m.1.trans gt.le, m.2.trans gt.le⟩
  exact ⟨fun e he => (ht₄ e he).imp (@sub _) (Or.imp (@sub _) (@sub _)),
    fun i hi => row₄ i (not_le_of_gt (gt.trans_le hi)) (row₃ i (gt.trans_le hi)),
    fun l lh => col₄ l (gt.trans_le lh)⟩

end Frontier

open Frontier

theorem balanced_sufficient {I L G : Type u} [Group G] [Infinite I] [Infinite L]
    {P : L → I → Option G} (hl : #L = #I) (hg : #G < #I)
    (r : ∀ l, ∃ i, P l i ≠ none) (c : ∀ i, ∃ l, P l i ≠ none)
    (hr : Room P) (hc : Room (flipP P)) : Solvable P := by
  let T := (#I).ord.toType
  obtain ⟨a⟩ := Cardinal.eq.mp (show #I = #T from (mk_ord_toType _).symm)
  obtain ⟨b⟩ := Cardinal.eq.mp (show #L = #T from hl.trans (mk_ord_toType _).symm)
  obtain ⟨M, hm, maximal⟩ := thin_max a b P
  apply finish a b hm.1
  intro t
  have wf : WellFounded (fun x y : T => x < y) := wellFounded_lt
  induction t using wf.induction with
  | h t ih =>
    by_contra gap
    have st : #(Iic t) < #I := by
      rw [← Iio_union_right]
      apply lt_of_le_of_lt (mk_union_le _ _)
      apply Cardinal.add_lt_of_lt (aleph0_le_mk I) (mk_Iio_ord_toType t)
      rw [mk_singleton]
      exact one_lt_aleph0.trans_le (aleph0_le_mk I)
    obtain ⟨N,hn,mn,done⟩ := close_square a b hl hg r c hr hc hm t st gap ih
    exact gap (done.mono (maximal N hn mn))

end InfiniteCM
