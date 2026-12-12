import InfiniteCM.ReesDefs

/-!
# More columns than row labels and group elements

A full-sized support in every sandwich row lets us label the columns by
incident rows, giving every label a full-sized fiber. A second labeling,
now by permutations of the row set, separates the two bijectivity conditions.
-/

open Cardinal

namespace InfiniteCM
universe u
variable {I L G : Type u}

namespace Wide

/-- Choosing a distinct representative when every permitted set is as
large as the whole indexing type. -/
private theorem representatives {X Y : Type u} (R : X → Y → Prop)
    (h : ∀ x, #X ≤ #{y // R x y}) :
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, R x (f x) := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq X
  have step (x : X) (q : ∀ y, r y x → Y) :
      ∃ z, R x z ∧ ∀ y h, z ≠ q y h := by
    let prev : {y // r y x} → Y := fun y => q y.1 y.2
    have hs : #(Set.range prev) < #{y // R x y} := by
      apply lt_of_lt_of_le _ (h x)
      apply lt_of_le_of_lt Cardinal.mk_range_le
      rw [Ordinal.card_typein]
      exact Cardinal.card_typein_lt r x hr
    by_contra bad
    have sub : ∀ z, R x z → z ∈ Set.range prev := by
      intro z hz
      by_contra out
      exact bad ⟨z, hz, fun y hy e => out ⟨⟨y, hy⟩, e.symm⟩⟩
    exact not_le.mpr hs (Cardinal.mk_le_of_injective
      (f := fun z : {y // R x y} => (⟨z.1, sub z.1 z.2⟩ : Set.range prev))
      (fun _ _ e => Subtype.ext (congrArg (fun t : Set.range prev => t.1) e)))
  choose nxt hx hn using step
  let wf : WellFounded r := IsWellFounded.wf
  let f : X → Y := wf.fix (C := fun _ => Y) nxt
  have hf (x : X) : f x = nxt x (fun y _ => f y) := wf.fix_eq nxt x
  have diff (x y : X) (hy : r y x) : f x ≠ f y := by
    rw [hf x]
    exact hn x (fun y _ => f y) y hy
  refine ⟨f, ?_, fun x => (hf x).symm ▸ hx x (fun y _ => f y)⟩
  intro x y e
  rcases trichotomous (r := r) x y with hxy | hxy | hxy
  · exact (diff y x hxy e.symm).elim
  · exact hxy
  · exact (diff x y hxy e).elim

private theorem labelEquiv (G : Type u) (s : I → L)
    (big : ∀ l, #{i // s i = l} = #(I × G)) :
    ∃ E : I ≃ L × I × G, ∀ i, (E i).1 = s i := by
  let e (l : L) := Classical.choice (Cardinal.eq.mp (big l))
  exact ⟨(Equiv.sigmaFiberEquiv s).symm.trans (Equiv.sigmaEquivProdOfEquiv e), fun _ => rfl⟩

variable [Infinite I] [Nonempty L] [Group G]

private theorem product_size (hg : #G ≤ #I) : #(I × G) = #I := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_left (aleph0_le_mk I) hg (mk_ne_zero G)]

private theorem labelColumns (P : L → I → Option G)
    (hl : #L ≤ #I) (hg : #G ≤ #I)
    (rows : ∀ l, #{i // P l i ≠ none} = #I)
    (cols : ∀ i, ∃ l, P l i ≠ none) :
    ∃ E : I ≃ L × I × G, ∀ i, P (E i).1 i ≠ none := by
  classical
  have sz : #(L × I) = #I := by
    rw [mk_prod, lift_id, lift_id, mul_eq_right (aleph0_le_mk I) hl (mk_ne_zero L)]
  obtain ⟨f, hf, hit⟩ := representatives (fun x : L × I => fun i => P x.1 i ≠ none)
    (fun x => by rw [sz, rows])
  choose d hd using cols
  let s := Function.extend f Prod.fst d
  have sf (x : L × I) : s (f x) = x.1 := hf.extend_apply _ _ _
  have h (i : I) : P (s i) i ≠ none := by
    by_cases h' : ∃ x, f x = i
    · obtain ⟨x, rfl⟩ := h'
      rw [sf]
      exact hit x
    · rw [show s i = d i from Function.extend_apply' _ _ i h']
      exact hd i
  have big (l : L) : #{i // s i = l} = #(I × G) := by
    rw [product_size hg]
    refine le_antisymm (mk_subtype_le _) (mk_le_of_injective
      (f := fun i : I => (⟨f (l, i), sf (l, i)⟩ : {j // s j = l})) ?_)
    exact fun _ _ e => (Prod.mk.inj (hf (congrArg Subtype.val e))).2
  obtain ⟨E, hE⟩ := labelEquiv G s big
  exact ⟨E, fun i => by rw [hE]; exact h i⟩

private theorem labelRows (hl : #L ≤ #I) (hg : #G ≤ #I) :
    ∃ F : L → I ≃ L × I × G, ∃ σ : I → Equiv.Perm L,
      ∀ l i, (F l i).1 = σ i l := by
  classical
  have sz : #(L × L × I) = #I := by
    simp only [mk_prod, lift_id, mul_eq_right (aleph0_le_mk I) hl (mk_ne_zero L)]
  obtain ⟨B⟩ := Cardinal.eq.mp sz
  let σ (i : I) := Equiv.swap (B.symm i).1 (B.symm i).2.1
  have sb (l m : L) (i : I) : σ (B (l, m, i)) l = m := by
    simp [σ]
  have big (l m : L) : #{i // σ i l = m} = #(I × G) := by
    rw [product_size hg]
    refine le_antisymm (mk_subtype_le _) (mk_le_of_injective
      (f := fun i : I => (⟨B (l,m,i), sb l m i⟩ : {j // σ j l = m})) ?_)
    intro i j e
    exact (Prod.mk.inj (Prod.mk.inj (B.injective (congrArg Subtype.val e))).2).2
  choose F hF using fun l => labelEquiv G (fun i => σ i l) (big l)
  exact ⟨F, σ, hF⟩

/-- The two labelings let us use each second factor once. Exchanging the
input group coordinate with the last coordinate of the labels leaves
a group translation on every output fiber. -/
private theorem construct (P : L → I → Option G)
    (hl : #L ≤ #I) (hg : #G ≤ #I)
    (rows : ∀ l, #{i // P l i ≠ none} = #I)
    (cols : ∀ i, ∃ l, P l i ≠ none) : Solvable P := by
  classical
  obtain ⟨E, hE⟩ := labelColumns P hl hg rows cols
  obtain ⟨F, σ, hF⟩ := labelRows hl hg
  choose p hp using fun i => Option.ne_none_iff_exists'.mp (hE i)
  let J (i : I) (g : G) (l : L) := E.symm (l, (F l i).2.1, g)
  let f : I × G × L → I × G × L := fun x =>
    let i := x.1
    let g := x.2.1
    let l := x.2.2
    (J i g l, (p (J i g l))⁻¹ * (F l i).2.2, (F l i).1)
  let fi : I × G × L → I × G × L := fun x =>
    let j := x.1
    let h := x.2.1
    let m := x.2.2
    ((F (E j).1).symm (m, (E j).2.1, p j * h), (E j).2.2, (E j).1)
  let z : I × G × L → I × G × L := fun x =>
    let i := x.1
    let g := x.2.1
    let l := x.2.2
    (i, g * (F l i).2.2, σ i l)
  let zi : I × G × L → I × G × L := fun x =>
    let i := x.1
    let k := x.2.1
    let m := x.2.2
    (i, k * (F ((σ i).symm m) i).2.2⁻¹, (σ i).symm m)
  refine ⟨f, z, Function.bijective_iff_has_inverse.mpr ⟨fi, ?_, ?_⟩,
    Function.bijective_iff_has_inverse.mpr ⟨zi, ?_, ?_⟩, ?_⟩
  · rintro ⟨i,g,l⟩
    simp [f, fi, J]
  · rintro ⟨j,h,m⟩
    simp [f, fi, J]
  · rintro ⟨i,g,l⟩
    simp [z, zi]
  · rintro ⟨i,k,m⟩
    simp [z, zi]
  · rintro ⟨i,g,l⟩
    refine ⟨p (J i g l), ?_, ?_⟩
    · simpa [f, J] using hp (J i g l)
    · simp [f, z, hF, mul_assoc]

private theorem necessary (P : L → I → Option G) (hl : #L < #I) (hg : #G < #I)
    (h : Solvable P) :
    (∀ l, #{i // P l i ≠ none} = #I) ∧ (∀ i, ∃ l, P l i ≠ none) := by
  obtain ⟨f, z, hf, _, hit⟩ := h
  have nz (x : I × G × L) : P x.2.2 (f x).1 ≠ none := by
    obtain ⟨p, hp, _⟩ := hit x
    rw [hp]
    exact Option.some_ne_none _
  constructor
  · intro l
    let e : I → {i // P l i ≠ none} × G × L := fun i =>
      (⟨(f (i,1,l)).1, nz (i,1,l)⟩, (f (i,1,l)).2)
    have inj : Function.Injective e := by
      intro i j eq
      have same := congrArg (fun y : {i // P l i ≠ none} × G × L => (y.1.1, y.2)) eq
      exact (Prod.mk.inj (hf.1 same)).1
    have le := Cardinal.mk_le_of_injective inj
    simp only [mk_prod, lift_id] at le
    refine le_antisymm (mk_subtype_le _) (le_of_not_gt fun lt => ?_)
    exact not_lt_of_ge le (Cardinal.mul_lt_of_lt (aleph0_le_mk I) lt
      (Cardinal.mul_lt_of_lt (aleph0_le_mk I) hg hl))
  · intro i
    obtain ⟨x, hx⟩ := hf.2 (i,1,Classical.arbitrary L)
    exact ⟨x.2.2, by simpa only [hx] using nz x⟩

end Wide

theorem wide_iff {I L G : Type u} [Group G] [Nonempty I] [Nonempty L] [Infinite I]
    (P : L → I → Option G) (hl : #L < #I) (hg : #G < #I) :
    Solvable P ↔ (∀ l, #{i // P l i ≠ none} = #I) ∧ (∀ i, ∃ l, P l i ≠ none) :=
  ⟨Wide.necessary P hl hg, fun h => Wide.construct P hl.le hg.le h.1 h.2⟩

end InfiniteCM
