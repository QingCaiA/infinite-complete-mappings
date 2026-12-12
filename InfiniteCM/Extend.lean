import InfiniteCM.Grid

/-!
# Small extensions of a matching

The recursion inside a batch of requests uses the initial ordinal of that
batch, rather than the ordinal used for the whole grid. The distinction
is important at successor cardinals.
-/

namespace InfiniteCM
open Cardinal Set
universe u

variable {I L G : Type u} [Group G] {P : L → I → Option G}
  {M : Set (Edge I L G)} {D : Set (Cell I L G)}

omit [Group G] in
private theorem apart_rev {e d : Edge I L G} (h : Apart e d) : Apart d e :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Process exactly the outstanding requests. The auxiliary label t is
chosen fresh too, so sparsity of its fibers is preserved. -/
private theorem batch {β : Type u} (hm : Matching P M)
    (f : Edge I L G → Cell I L G) (t : Edge I L G → β)
    (step : ∀ z ∈ D, ∀ K : Set (Edge I L G), #K < #D →
      ∃ e, Hit P e.1 e.2.1 e.2.2 ∧ f e = z ∧
        ∀ d ∈ M ∪ K, f d ≠ z → Apart e d ∧ t e ≠ t d) :
    ∃ N, Added P M N D f ∧ ∀ b, Sparse M (fun e => t e = b) → Sparse N (fun e => t e = b) := by
  classical
  let U := D \ (f '' M)
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq U
  let prev (x : U) (q : ∀ y, r y x → Edge I L G) :=
    Set.range (fun y : {y // r y x} => q y.val y.property)
  have small (x : U) (q : ∀ y, r y x → Edge I L G) : #(prev x q) < #D := by
    apply lt_of_le_of_lt Cardinal.mk_range_le
    rw [Ordinal.card_typein]
    exact lt_of_lt_of_le (Cardinal.card_typein_lt r x hr)
      (mk_le_mk_of_subset (show U ⊆ D from fun _ h => h.1))
  have chooseStep (x : U) (q : ∀ y, r y x → Edge I L G) :=
    step x.val x.property.1 (prev x q) (small x q)
  choose nxt hit label sep using chooseStep
  let wf : WellFounded r := IsWellFounded.wf
  let p : U → Edge I L G := wf.fix (C := fun _ => Edge I L G) nxt
  have recEq (x : U) : p x = nxt x (fun y _ => p y) := wf.fix_eq nxt x
  have left (x : U) : f (p x) = x.val := by rw [recEq]; exact label _ _
  have old (x : U) (d : Edge I L G) (hd : d ∈ M) : Apart (p x) d ∧ t (p x) ≠ t d := by
    rw [recEq]
    exact sep x _ d (Or.inl hd) (fun h => x.property.2 ⟨d, hd, h⟩)
  have earlier (x y : U) (h : r y x) : Apart (p x) (p y) ∧ t (p x) ≠ t (p y) := by
    rw [recEq x]
    refine sep x _ _ (Or.inr ⟨⟨y, h⟩, rfl⟩) ?_
    rw [left]
    exact fun eq => (irrefl_of r x) (Subtype.ext eq ▸ h)
  have pair (x y : U) : p x = p y ∨ Apart (p x) (p y) ∧ t (p x) ≠ t (p y) := by
    rcases trichotomous (r := r) x y with h | h | h
    · exact Or.inr ⟨apart_rev (earlier y x h).1, (earlier y x h).2.symm⟩
    · exact Or.inl (congrArg p h)
    · exact Or.inr (earlier x y h)
  refine ⟨M ∪ Set.range p, ⟨⟨?_, ?_⟩, subset_union_left, ?_, ?_⟩, ?_⟩
  · rintro e (he | ⟨x, rfl⟩)
    · exact hm.1 e he
    · rw [recEq]
      exact hit x _
  · rintro e (he | ⟨x, rfl⟩) d (hd | ⟨y, rfl⟩)
    · exact hm.2 e he d hd
    · exact Or.inr (apart_rev (old y e he).1)
    · exact Or.inr (old x d hd).1
    · exact (pair x y).imp_right And.left
  · rintro e (he | ⟨x, rfl⟩)
    · exact Or.inl he
    · exact Or.inr ((left x).symm ▸ x.property.1)
  · intro z hz
    by_cases used : z ∈ f '' M
    · exact Set.image_mono subset_union_left used
    · let x : U := ⟨z, hz, used⟩
      exact ⟨p x, Or.inr ⟨x, rfl⟩, left x⟩
  · rintro b hb e (he | ⟨x, rfl⟩) d (hd | ⟨y, rfl⟩) h k
    · exact hb e he d hd h k
    · exact ((old y e he).2 (k.trans h.symm)).elim
    · exact ((old x d hd).2 (h.trans k.symm)).elim
    · exact (pair x y).resolve_right fun h' => h'.2 (h.trans k.symm)

omit [Group G] in
private theorem roomChoice {A B E : Type u} [Infinite A] {Q : B → A → Option G}
    (hr : Room Q) {M K : Set E} {c : Cardinal.{u}}
    (sm : #M < #A) (sk : #K < c) (sc : c < #A)
    (a : E → A) (b : E → B × G) (q : E → Prop)
    (hs : ∀ e ∈ M, ∀ d ∈ M, q e → q d → e = d) :
    ∃ j w, Q w.1 j ≠ none ∧
      ∀ d ∈ M ∪ K, j ≠ a d ∧ ((d ∈ M → q d) → w ≠ b d) := by
  let J := a '' (M ∪ K)
  have sj : #J < #A := lt_of_le_of_lt mk_image_le <| lt_of_le_of_lt (mk_union_le _ _)
    (Cardinal.add_lt_of_lt (aleph0_le_mk A) sm (sk.trans sc))
  let H := {d ∈ M | q d}
  have sh : #H ≤ 1 := mk_le_one_iff_set_subsingleton.mpr
    fun e he d hd => hs e he.1 d hd.1 he.2 hd.2
  let T := b '' (K ∪ H)
  let W := {w : B × G | ∃ j, j ∉ J ∧ Q w.1 j ≠ none}
  have st : #T < #W := by
    have h : #K + 1 < c + 1 := by
      rw [← not_le, Cardinal.add_le_add_iff_of_lt_aleph0 one_lt_aleph0]
      exact not_le_of_gt sk
    exact lt_of_le_of_lt mk_image_le <| lt_of_le_of_lt (mk_union_le _ _) <|
      lt_of_le_of_lt (add_le_add_left sh _) <| lt_of_lt_of_le h <|
        hr J sj (c + 1) (Cardinal.add_lt_of_lt (aleph0_le_mk A) sc
          (lt_of_lt_of_le one_lt_aleph0 (aleph0_le_mk A)))
  obtain ⟨w, ⟨j, hj, hw⟩, out⟩ := Set.not_subset.mp
    (show ¬ W ⊆ T from fun h => not_le_of_gt st (mk_le_mk_of_subset h))
  refine ⟨j, w, hw, fun d hd => ⟨fun eq => hj ⟨d, hd, eq.symm⟩, fun h eq =>
    out ⟨d, ?_, eq.symm⟩⟩⟩
  exact hd.elim (fun h' => Or.inr ⟨h', h h'⟩) Or.inl

theorem add_row [Infinite I] (hr : Room P) (hm : Matching P M) (sm : #M < #I)
    (sd : #D < #I) (i : I) (hi : ∀ z ∈ D, z.1 = i)
    (hs : Sparse M (fun e => e.2.2.1 = i)) :
    ∃ N, Added P M N D (fun e => e.2.2) := by
  suffices h : ∃ N, Added P M N D (fun e => e.2.2) ∧
      ∀ b, Sparse M (fun e => e.2.2 = b) → Sparse N (fun e => e.2.2 = b) from
    h.imp fun _ => And.left
  apply batch hm
  rintro ⟨a, k, m⟩ hz K sk
  have ha : a = i := hi _ hz
  obtain ⟨j, ⟨l, g⟩, hp, fresh⟩ := roomChoice hr sm sk sd
    (fun d => d.2.1.1) (fun d => (d.1.2.2, d.1.2.1)) (fun d => d.2.2.1 = i) hs
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
  refine ⟨((a, g, l), (j, (g * p)⁻¹ * k, m), (a, k, m)), ⟨p, hp, ?_⟩, rfl,
    fun d hd ne => ⟨⟨?_, ?_, Ne.symm ne⟩, Ne.symm ne⟩⟩
  · change (a, k, m) = (a, g * p * ((g * p)⁻¹ * k), m)
    rw [mul_inv_cancel_left]
  · intro eq
    apply (fresh d hd).2 _ (congrArg (fun x : Cell I L G => (x.2.2, x.2.1)) eq)
    intro mem
    obtain ⟨_, _, mul⟩ := hm.1 d mem
    rw [mul, ← eq]
    exact ha
  · exact fun eq => (fresh d hd).1 (congrArg Prod.fst eq)

theorem add_col [Infinite L] (hr : Room (flipP P)) (hm : Matching P M) (sm : #M < #L)
    (sd : #D < #L) (l : L) (hl : ∀ z ∈ D, z.2.2 = l)
    (hs : Sparse M (fun e => e.2.2.2.2 = l)) :
    ∃ N, Added P M N D (fun e => e.2.2) := by
  suffices h : ∃ N, Added P M N D (fun e => e.2.2) ∧
      ∀ b, Sparse M (fun e => e.2.2 = b) → Sparse N (fun e => e.2.2 = b) from
    h.imp fun _ => And.left
  apply batch hm
  rintro ⟨a, k, m⟩ hz K sk
  have hm' : m = l := hl _ hz
  obtain ⟨r, ⟨j, h⟩, hp, fresh⟩ := roomChoice hr sm sk sd
    (fun d => d.1.2.2) (fun d => (d.2.1.1, d.2.1.2.1)) (fun d => d.2.2.2.2 = l) hs
  have hn : P r j ≠ none := by
    intro h0
    apply hp
    simp [flipP, h0]
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
  refine ⟨((a, k * h⁻¹ * p⁻¹, r), (j, h, m), (a, k, m)), ⟨p, hp, ?_⟩, rfl,
    fun d hd ne => ⟨⟨?_, ?_, Ne.symm ne⟩, Ne.symm ne⟩⟩
  · change (a, k, m) = (a, k * h⁻¹ * p⁻¹ * p * h, m)
    rw [inv_mul_cancel_right, inv_mul_cancel_right]
  · exact fun eq => (fresh d hd).1 (congrArg (fun x : Cell I L G => x.2.2) eq)
  · intro eq
    apply (fresh d hd).2 _ (congrArg (fun x : Cell I L G => (x.1, x.2.1)) eq)
    intro mem
    obtain ⟨_, _, mul⟩ := hm.1 d mem
    rw [mul, ← eq]
    exact hm'

private theorem newLabel {A E : Type u} [Infinite A] {B : Set A} {M K : Set E}
    (sb : #B < #A) (sm : #M < #A) (sk : #K < #A) (f g : E → A) :
    ∃ a, a ∉ B ∧ ∀ e ∈ M ∪ K, a ≠ f e ∧ a ≠ g e := by
  have small : #(M ∪ K : Set E) < #A :=
    lt_of_le_of_lt (mk_union_le _ _) (Cardinal.add_lt_of_lt (aleph0_le_mk A) sm sk)
  let T := B ∪ (f '' (M ∪ K) ∪ g '' (M ∪ K))
  have st : #T < #A := lt_of_le_of_lt (mk_union_le _ _) <|
    Cardinal.add_lt_of_lt (aleph0_le_mk A) sb <| lt_of_le_of_lt (mk_union_le _ _) <|
      Cardinal.add_lt_of_lt (aleph0_le_mk A) (lt_of_le_of_lt mk_image_le small)
        (lt_of_le_of_lt mk_image_le small)
  obtain ⟨a, _, ha⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ T from fun h =>
    not_le_of_gt st (mk_univ ▸ mk_le_mk_of_subset h))
  exact ⟨a, fun mem => ha (Or.inl mem), fun e he =>
    ⟨fun eq => ha (Or.inr (Or.inl ⟨e, he, eq.symm⟩)),
      fun eq => ha (Or.inr (Or.inr ⟨e, he, eq.symm⟩))⟩⟩

theorem add_x [Infinite L] (hr : ∀ l, ∃ i, P l i ≠ none) (hm : Matching P M)
    (sm : #M < #L) (sd : #D < #L) (B : Set L) (sb : #B < #L) :
    ∃ N, Added P M N D (fun e => e.1) ∧
      ∀ l ∉ B, Sparse M (fun e => e.2.2.2.2 = l) → Sparse N (fun e => e.2.2.2.2 = l) := by
  have step (x : Cell I L G) (_ : x ∈ D) (K : Set (Edge I L G)) (sk : #K < #D) :
      ∃ e : Edge I L G, Hit P e.1 e.2.1 e.2.2 ∧ e.1 = x ∧
        ∀ d ∈ M ∪ K, d.1 ≠ x → Apart e d ∧ e.2.2.2.2 ≠ d.2.2.2.2 := by
    obtain ⟨i, hp⟩ := hr x.2.2
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨l, _, h⟩ := newLabel sb sm (sk.trans sd) (fun e => e.2.1.2.2) (fun e => e.2.2.2.2)
    let col := fun y : Cell I L G => y.2.2
    exact ⟨(x, (i, 1, l), (x.1, x.2.1 * p * 1, l)), ⟨p, hp, rfl⟩, rfl,
      fun d hd ne => ⟨⟨ne.symm, fun eq => (h d hd).1 (congrArg col eq),
        fun eq => (h d hd).2 (congrArg col eq)⟩, (h d hd).2⟩⟩
  obtain ⟨N, h, hs⟩ := batch hm (fun e => e.1) (fun e => e.2.2.2.2) step
  exact ⟨N, h, fun l _ => hs l⟩

theorem add_y [Infinite I] (hr : ∀ i, ∃ l, P l i ≠ none) (hm : Matching P M)
    (sm : #M < #I) (sd : #D < #I) (B : Set I) (sb : #B < #I) :
    ∃ N, Added P M N D (fun e => e.2.1) ∧
      ∀ i ∉ B, Sparse M (fun e => e.2.2.1 = i) → Sparse N (fun e => e.2.2.1 = i) := by
  have step (y : Cell I L G) (_ : y ∈ D) (K : Set (Edge I L G)) (sk : #K < #D) :
      ∃ e : Edge I L G, Hit P e.1 e.2.1 e.2.2 ∧ e.2.1 = y ∧
        ∀ d ∈ M ∪ K, d.2.1 ≠ y → Apart e d ∧ e.2.2.1 ≠ d.2.2.1 := by
    obtain ⟨l, hp⟩ := hr y.1
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨i, _, h⟩ := newLabel sb sm (sk.trans sd) (fun e => e.1.1) (fun e => e.2.2.1)
    exact ⟨((i, 1, l), y, (i, 1 * p * y.2.1, y.2.2)), ⟨p, hp, rfl⟩, rfl,
      fun d hd ne => ⟨⟨fun eq => (h d hd).1 (congrArg Prod.fst eq), ne.symm,
        fun eq => (h d hd).2 (congrArg Prod.fst eq)⟩, (h d hd).2⟩⟩
  obtain ⟨N, h, hs⟩ := batch hm (fun e => e.2.1) (fun e => e.2.2.1) step
  exact ⟨N, h, fun i _ => hs i⟩

end InfiniteCM
