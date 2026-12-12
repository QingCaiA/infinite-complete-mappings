import InfiniteCM.Rees
import InfiniteCM.Wide
import InfiniteCM.Capacity
import InfiniteCM.Balanced

/-!
# Complete mappings of infinite Rees semigroups

The conditions on the sandwich matrix below only involve the positions of
its nonzero entries. When the group has at least as many elements as each
index set, the three conditional clauses have false premises. Otherwise
one index set dominates strictly or the two index sets have equal size.
-/

namespace InfiniteCM
open Cardinal
universe u

variable {I L G : Type u} [Group G]

/-- Support criterion, with one row for each `l : L` and one column for
each `i : I`. In the square case `Room` tests the remaining labels against
*every* smaller cardinal. -/
structure Criterion (P : L → I → Option G) : Prop where
  rows : ∀ l, ∃ i, P l i ≠ none
  cols : ∀ i, ∃ l, P l i ≠ none
  wide : #L < #I → #G < #I → ∀ l, #{i // P l i ≠ none} = #I
  tall : #I < #L → #G < #L → ∀ i, #{l // P l i ≠ none} = #L
  square : #L = #I → #G < #I → Room P ∧ Room (flipP P)

private theorem flip_nonzero (P : L → I → Option G) (i : I) (l : L) :
    flipP P i l ≠ none ↔ P l i ≠ none := by
  cases h : P l i <;> simp [flipP, h]

private theorem infinite_dominant {I L G X : Type u} [Infinite (Option (I × G × L))]
    (hi : #I ≤ #X) (hl : #L ≤ #X) (hg : #G ≤ #X) : Infinite X := by
  apply Cardinal.infinite_iff.mpr
  apply le_of_not_gt
  intro small
  have tooSmall : #(Option (I × G × L)) < ℵ₀ := by
    simp only [mk_option, mk_prod, lift_id]
    exact add_lt_aleph0 (mul_lt_aleph0 (hi.trans_lt small)
      (mul_lt_aleph0 (hg.trans_lt small) (hl.trans_lt small))) one_lt_aleph0
  exact not_lt_of_ge (aleph0_le_mk _) tooSmall

section InfiniteCarrier

variable [Nonempty I] [Nonempty L] [Infinite (Option (I × G × L))]

private theorem necessary_criterion {P : L → I → Option G} (h : Solvable P) :
    Criterion P := by
  obtain ⟨r, c⟩ := regular_of_solvable h
  refine ⟨r, c, ?_, ?_, ?_⟩
  · intro hl hg
    haveI : Infinite I := infinite_dominant (I := I) le_rfl hl.le hg.le
    exact ((wide_iff P hl hg).mp h).1
  · intro hi hg
    haveI : Infinite L := infinite_dominant (L := L) hi.le le_rfl hg.le
    have ht := ((wide_iff (flipP P) hi hg).mp ((flip_iff P).mpr h)).1
    simpa only [flip_nonzero] using ht
  · intro hl hg
    haveI : Infinite I := infinite_dominant (I := I) le_rfl hl.le hg.le
    haveI : Infinite L := infinite_dominant (L := L) hl.ge le_rfl (hg.le.trans hl.ge)
    exact ⟨room_of_solvable hl hg h,
      room_of_solvable hl.symm (hg.trans_eq hl.symm) ((flip_iff P).mpr h)⟩

/-- Complete characterization for arbitrary infinite zero-adjoined Rees
matrix semigroups with both index sets nonempty. -/
theorem classification (P : L → I → Option G) : HasCM (reesZero P) ↔ Criterion P := by
  rw [zero_iff]
  refine ⟨necessary_criterion, fun h => ?_⟩
  by_cases big : #I ≤ #G ∧ #L ≤ #G
  · haveI : Infinite G := infinite_dominant (G := G) big.1 big.2 le_rfl
    exact group_large P big.1 big.2 h.rows h.cols
  rcases lt_trichotomy (#L) (#I) with hl | hl | hi
  · have hg : #G < #I := lt_of_not_ge fun he => big ⟨he, hl.le.trans he⟩
    haveI : Infinite I := infinite_dominant (I := I) le_rfl hl.le hg.le
    exact (wide_iff P hl hg).mpr ⟨h.wide hl hg, h.cols⟩
  · have hg : #G < #I := lt_of_not_ge fun he => big ⟨he, hl.le.trans he⟩
    haveI : Infinite I := infinite_dominant (I := I) le_rfl hl.le hg.le
    haveI : Infinite L := infinite_dominant (L := L) hl.ge le_rfl (hg.le.trans hl.ge)
    exact balanced_sufficient hl hg h.rows h.cols (h.square hl hg).1 (h.square hl hg).2
  · have hg : #G < #L := lt_of_not_ge fun he => big ⟨hi.le.trans he, he⟩
    haveI : Infinite L := infinite_dominant (L := L) hi.le le_rfl hg.le
    rw [← flip_iff P, wide_iff _ hi hg]
    simpa only [flip_nonzero] using And.intro (h.tall hi hg) h.rows

end InfiniteCarrier

omit [Group G] in
private theorem all_present {X : Type u} (p : X → G) :
    #{x // some (p x) ≠ none} = #X := by
  refine le_antisymm (mk_subtype_le _) (mk_le_of_injective
    (f := fun x => (⟨x, Option.some_ne_none _⟩ : {x // some (p x) ≠ none})) ?_)
  exact fun _ _ eq => congrArg Subtype.val eq

/-- Every infinite ordinary Rees matrix semigroup has a complete mapping. -/
theorem ordinary [Nonempty I] [Nonempty L] [Infinite (I × G × L)]
    (P : L → I → G) : HasCM (rees P) := by
  rw [ordinary_iff, ← zero_iff, classification]
  refine ⟨fun _ => ⟨Classical.arbitrary I, Option.some_ne_none _⟩,
    fun _ => ⟨Classical.arbitrary L, Option.some_ne_none _⟩,
    fun _ _ l => all_present (P l), fun _ _ i => all_present (fun l => P l i), ?_⟩
  intro hl hg
  haveI : Infinite I := infinite_dominant (I := I) le_rfl hl.le hg.le
  haveI : Infinite L := infinite_dominant (L := L) hl.ge le_rfl (hg.le.trans hl.ge)
  exact ⟨full_room P hl, full_room (fun i l => (P l i)⁻¹) hl.symm⟩

/-- For countably infinite row and column sets and finite group, the support
must meet every row and column and have no finite vertex cover. -/
theorem countable [Infinite I] [Countable I] [Infinite L] [Countable L] [Finite G]
    (P : L → I → Option G) :
    HasCM (reesZero P) ↔
      (∀ l, ∃ i, P l i ≠ none) ∧ (∀ i, ∃ l, P l i ≠ none) ∧
      ∀ (A : Set L) (B : Set I), A.Finite → B.Finite →
        ∃ l, l ∉ A ∧ ∃ i, i ∉ B ∧ P l i ≠ none := by
  have hl : #L = #I := (mk_eq_aleph0 L).trans (mk_eq_aleph0 I).symm
  have hg : #G < #I := (lt_aleph0_of_finite G).trans_eq (mk_eq_aleph0 I).symm
  rw [classification]
  constructor
  · intro h
    exact ⟨h.rows, h.cols, (room_countable_iff P).mp (h.square hl hg).1⟩
  · rintro ⟨r, c, out⟩
    refine ⟨r, c, fun ht => False.elim (hl.not_lt ht), fun ht => False.elim (hl.not_gt ht),
      fun _ _ => ⟨(room_countable_iff P).mpr out, (room_countable_iff (flipP P)).mpr ?_⟩⟩
    intro B A hB hA
    obtain ⟨l, hl', i, hi, hp⟩ := out A B hA hB
    exact ⟨i, hi, l, hl', (flip_nonzero P i l).mpr hp⟩

end InfiniteCM
