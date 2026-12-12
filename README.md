# Complete mappings of infinite Rees matrix semigroups

[中文说明](README.zh-CN.md) · [Mathematical note](NOTE.md) · [Claim-to-proof index](CLAIMS.md) · [Priority review](PRIORITY.md) · [Verification transcript](verification/check.txt)

**Research question.** For which infinite Rees matrix semigroups, with or without zero, does a complete mapping exist? This is one of the classification questions in [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.2, p. 59](https://arxiv.org/pdf/2608.25092v1#page=59). We also address their question about reduction to principal factors. The broader classifications of arbitrary infinite regular semigroups and inverse semigroups remain outside these results.

A complete mapping of a semigroup $S$ is a bijection $f:S\to S$ such that $x\mapsto xf(x)$ is also a bijection. The two permutations select one entry of each row, column and symbol in the multiplication table.

## Results

* **With zero.** [`classification`](InfiniteCM/Classification.lean) gives necessary and sufficient conditions at every infinite carrier cardinality, for any group and any sandwich matrix with nonempty index sets. The tests use the support of the matrix and cardinalities. The [note](NOTE.md#the-cardinal-criterion) gives the full statement, including the equal-index case.
* **Countable example of the criterion.** When both index sets are countably infinite and the group is finite, every row and column must be nonempty and no finite collection of rows and columns may cover all nonzero entries. Together these conditions suffice. [Two examples](InfiniteCM/Examples.lean) illustrate both the finite-cover obstruction and why a system of distinct representatives for the rows is unnecessary.
* **Without zero.** [`ordinary`](InfiniteCM/Classification.lean) proves existence for every infinite ordinary Rees matrix semigroup. Earlier group and finite-block results already give a short route to this conclusion.
* **Principal factors.** [`counterexample` and `same_factors_different_outcomes`](InfiniteCM/Factors.lean) exhibit a countable commutative inverse semigroup with a complete mapping although every principal factor fails the test, and another semigroup with matching factors and the opposite answer. Local complete mappings always glue. [Two chain hypotheses](InfiniteCM/Chains.lean) restore the converse.

These are AI-assisted mathematical results checked in Lean 4. There is no claim of peer review, worldwide priority or first formalization. [The comparison](PRIORITY.md) separates established ingredients, direct consequences and results for which no matching source was located.

## Reproduce

Use Git, Python 3.10+ and the [Lean toolchain manager](https://github.com/leanprover/elan). Start from a fresh checkout. The cache command fetches the pinned dependencies and retrieves mathlib’s binary cache. The last command runs the checks.

```sh
git clone https://github.com/QingCaiA/infinite-complete-mappings.git
cd infinite-complete-mappings
lake exe cache get
python verify.py
```

The version is Lean **4.19.0** (`6caaee842e94`). [The Lake configuration](lakefile.toml) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [The manifest](lake-manifest.json) fixes all eight dependency revisions. Python uses only its standard library. Use `python verify.py --record` to write a new transcript. The verification steps can also be run individually.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The [recorded run](verification/check.txt) rebuilt all 15 local modules. It printed 51 public theorem signatures and their individual axiom dependencies. [Audit.lean](Audit.lean) also checks the transitive axiom union over **all 161 distinct local declarations**, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` occur. [Replay.lean](Replay.lean) submits the local declarations to Lean's kernel in a fresh environment with only dependency imports. It rejects local axioms, unsafe and partial constants. One generated equation lemma is present twice with identical statement and proof. Replay checked 161 unique declarations, including 118 theorem declarations.

Replay uses the same Lean kernel with trusted external dependencies. It does not recheck all of mathlib from source or provide a second implementation of the kernel. Some definitions use `noncomputable` to avoid executable code generation and its compiler-only auxiliary declarations. This leaves the definitions and proof terms subject to kernel checking. The research proofs use no native evaluation oracle. The audit and replay tooling adapts the author's [earlier project](https://github.com/QingCaiA/hidden-left-spectrum), with a separate proof development here.
