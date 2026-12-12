# Statement audit

The scope is [Problem 15.2 on printed page 59](https://arxiv.org/pdf/2608.25092v1#page=59). The multiplication conventions and the predicate are taken from the same paper, in particular pp. 1, 11–12 and §§5–6. All declaration names below are relative to `InfiniteCM`. See [the exact printed signatures and axiom sets](verification/check.txt). The worked source contains the proofs, including all of the auxiliaries used by the note.

## Definitions and quantifiers

* [`HasCM`](InfiniteCM/Basic.lean#L9) quantifies over a function on the entire carrier. Both that function and left-input times chosen right-input are bijections. It imposes no involution or algebra-homomorphism condition.
* [`rees` and `reesZero`](InfiniteCM/Rees.lean#L23) use the carrier $I\times G\times\Lambda$ or its `Option` type. The sandwich matrix receives the last index of the first operand and first index of the second. Group factors occur in that order. `none` is a separate zero. Associativity is proved by `rees_assoc` and `reesZero_assoc`.
* [`Hit` and `Solvable`](InfiniteCM/ReesDefs.lean#L10) use two bijections on nonzero cells. The nonzero coefficient is witnessed explicitly. [`zero_iff` and `ordinary_iff`](InfiniteCM/Rees.lean#L59) prove equivalence to the original predicates. [`flip_hit` and `flip_iff`](InfiniteCM/Rees.lean#L110) justify the exchange of indices and inversion in `flipP`.
* The group is arbitrary and may be noncommutative. The two index sets are nonempty. The general theorems require infinitude of the **carrier**. The three type parameters can be in any common universe. The two concrete natural-index examples take groups in `Type 0`. The Lean proofs use classical choice.
* [`Factors.ideal`, `Fiber` and `factorOp`](InfiniteCM/Factors.lean#L27) expand the identity in $S^1xS^1$ into four cases. A class uses **equality** of ideals. Each factor adds a zero, even for a bottom class. `∀ x` ranges over the original carrier so every realized class occurs. [`CommInverse`](InfiniteCM/Factors.lean#L100) includes associativity, commutativity and uniqueness of a mutual inverse.

## Rees results

| Result and scope | Declaration and where checked |
| --- | --- |
| Infinite zero case, both directions, including matrices with an empty row or column | [`classification`](InfiniteCM/Classification.lean#L69) with the five fields of [`Criterion`](InfiniteCM/Classification.lean#L24) |
| Necessity of meeting every row and column | [`regular_of_solvable`](InfiniteCM/Rees.lean#L142) |
| Group at least as large as either index set, allowing ties | [`group_large`](InfiniteCM/Rees.lean#L159) with [`infinite_matching`](InfiniteCM/Bateman.lean#L83). [`group_hasCM`](InfiniteCM/Bateman.lean#L151) separately re-proves Bateman’s group theorem. |
| One index set strictly dominates both other sizes | [`wide_iff`](InfiniteCM/Wide.lean#L189), [construction](InfiniteCM/Wide.lean#L118) and `flip_iff` for the other orientation |
| Equal index sizes, smaller group, both tests necessary | [`Room`](InfiniteCM/Grid.lean#L18) and [`room_of_solvable`](InfiniteCM/Capacity.lean#L16), used twice in [`necessary_criterion`](InfiniteCM/Classification.lean#L50). The deletions and the tested cardinal are independently quantified. |
| Same hypotheses, sufficiency for arbitrary infinite index cardinal | [`balanced_sufficient`](InfiniteCM/Balanced.lean#L116). The proof uses [square extension](InfiniteCM/Balanced.lean#L31), [`add_row`, `add_col`, `add_x` and `add_y`](InfiniteCM/Extend.lean#L114), [`thin_max`](InfiniteCM/Frontier.lean#L85), `square_small`, `small`, `Covered.mono`, `solution` and `finish`. |
| All entries in the group, ordinary infinite semigroup | [`ordinary`](InfiniteCM/Classification.lean#L98) with [`full_room`](InfiniteCM/Capacity.lean#L68) |
| Both index sets countably infinite, group finite, equivalence to the stated support test | [`countable`](InfiniteCM/Classification.lean#L111) with [`room_countable_iff`](InfiniteCM/Capacity.lean#L82) |
| Natural indices, cross support, no empty row or column, existence iff group infinite | [`Examples.cross_support` and `Examples.cross_iff`](InfiniteCM/Examples.lean#L8) |
| Natural indices, truncated predecessor pattern, no supported row injection for any group, existence for every finite group | [`Examples.fork_no_injection` and `Examples.fork_hasCM`](InfiniteCM/Examples.lean#L28) |

## Principal factors

| Result and scope | Declaration and where checked |
| --- | --- |
| If all factors admit complete mappings, so does the whole semigroup, without a cardinal restriction | [`Factors.of_all_factors`](InfiniteCM/Factors.lean#L77). The gluing argument works even for the displayed predicates on a binary operation without associativity. |
| Converse under exclusion of injective integer-indexed weak descent with a strict step from 0 to 1 | [`Factors.factor_iff_no_weak_chain`](InfiniteCM/Chains.lean#L69) requires associativity and no such function. Classes may be infinite. |
| Converse under finiteness of **each** class and exclusion of strict integer-indexed descent | [`Factors.factor_iff_no_strict_chain`](InfiniteCM/Chains.lean#L148). The set of classes need not be finite. |
| Arbitrary meet semilattice times the XOR group, class description, isomorphism of each factor to XOR with zero, failure for every factor | [`Factors.comm_inverse`, `mem_ideal`, `same_class`, `levelEquiv`, `factorEquiv`, `factorEquiv_mul` and `all_factors_fail`](InfiniteCM/Factors.lean#L127) with [`zeroXor_noCM`](InfiniteCM/Factors.lean#L109) |
| Integer-level formula, its product and both required bijections | [`Factors.shift`, `selected_product`, `shift_bijective`, `product_bijective` and `integer_hasCM`](InfiniteCM/Factors.lean#L227). [`counterexample`](InfiniteCM/Factors.lean#L321) packages countability, infinitude, the semigroup properties and both answers. |
| Obstruction for any greatest level, including reversed naturals | [`Factors.greatest_noCM` and `twin_noCM`](InfiniteCM/Factors.lean#L265) |
| Equinumerous level sets give matching factors. Two countably infinite commutative inverse semigroups have opposite answers with matched factors, all failing locally. | [`Factors.MatchedFactors`, `match_of_equiv`, `twins_match` and `same_factors_different_outcomes`](InfiniteCM/Factors.lean#L297). The carrier bijection respects and reflects the class partition. Corresponding factors have zero-preserving multiplicative equivalences. Order of distinct classes and their connecting maps are outside the assertion. |

No theorem here decides existence for all infinite inverse or regular semigroups. No completeness assertion is made about a literature search.
