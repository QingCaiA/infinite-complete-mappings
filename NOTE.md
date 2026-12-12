# Complete mappings, support and principal factors

This note gives the statements and proof ideas for the parts of [Problem 15.2](https://arxiv.org/pdf/2608.25092v1#page=59) treated here. [CLAIMS.md](CLAIMS.md) links each result to its Lean declaration. All cardinal arguments use classical choice.

## The cardinal criterion

Let $G$ be any group, let $I,\Lambda$ be nonempty sets, and put $a=|I|$, $b=|\Lambda|$, $q=|G|$. The nonzero cells form $X=I\times G\times\Lambda$. A sandwich matrix $P$ has rows indexed by $\Lambda$ and columns by $I$, with entries in $G$ or a separate zero. In $M^0(G,I,\Lambda,P)$ the extra element $0$ is absorbing. For $x=(i,g,\lambda)$ and $y=(j,h,\mu)$, if $P_{\lambda j}=p\ne 0$ the product is $(i,gph,\mu)$, and otherwise the product is $0$. Write $E$ for the support, the set of nonzero positions $(\lambda,j)$. In particular the group identity counts as nonzero.

**Theorem** ([`classification`](InfiniteCM/Classification.lean)). Suppose $M^0$ is infinite. A complete mapping exists if and only if every row and every column of $P$ meets $E$ and the applicable condition below holds.

| Cardinalities | Additional condition |
| --- | --- |
| $q\ge a$ and $q\ge b$ | None |
| $a>b$ and $a>q$ | Each row has $a$ nonzero entries |
| $b>a$ and $b>q$ | Each column has $b$ nonzero entries |
| $a=b=\kappa>q$ | Both deletion tests below |

In the last case use **every** cardinal $c<\kappa$.

1. For every $J\subseteq I$ with $|J|<\kappa$, there are at least $c$ pairs $(\lambda,g)\in\Lambda\times G$ such that $P_{\lambda j}\ne0$ for some $j\notin J$.
2. For every $A\subseteq\Lambda$ with $|A|<\kappa$, there are at least $c$ pairs $(j,h)\in I\times G$ such that $P_{\lambda j}\ne0$ for some $\lambda\notin A$.

The quantifier is $c<\kappa$, including at successor cardinals. The proof makes no regularity assumption on $\kappa$. See [`Room` and `flipP`](InfiniteCM/Grid.lean).

**Countable specialization** ([`countable`](InfiniteCM/Classification.lean)). For two countably infinite index sets and finite $G$, keep the nonempty row and column requirements. The additional condition says that for all finite $A\subseteq\Lambda$ and $B\subseteq I$ some nonzero position lies outside both. Indeed after deleting finitely many columns one needs infinitely many incident rows, and the same condition works with the roles reversed.

**Ordinary Rees matrices** ([`ordinary`](InfiniteCM/Classification.lean)). With all entries in $G$ and no absorbing zero adjoined, every infinite $M(G,I,\Lambda,P)$ has a complete mapping. This follows here by full support and the equivalence with the nonzero matching problem.

### Why all three coordinates matter

The selected product at zero is zero. Injectivity of the product permutation forces the second-operand permutation to fix zero too. Off zero, seek triples $(x,y,z)$ with $xy=z\ne0$, using every cell exactly once in each of the three coordinates. This is [`zero_iff`](InfiniteCM/Rees.lean). An empty row or column prevents coverage of a first or second operand. Interchanging the inputs and sending $(i,g,\lambda)$ to $(\lambda,g^{-1},i)$ transposes the support and inverts its nonzero entries. This accounts for the two orientations.

**When the group is largest**, each fixed coordinate can be completed in $q$ ways with no repetitions in either of the other two coordinates. For a fixed input, fix a compatible sandwich position and vary the other group label. For a fixed product, vary the first label and solve for the second. Well-order the three sets of requests together using their initial ordinal. At each step fewer than $q$ earlier triples can interfere, so an uncovered request has a fresh completion. This is the argument of [`infinite_matching`](InfiniteCM/Bateman.lean) and [`group_large`](InfiniteCM/Rees.lean).

**When the column index dominates**, fix $\lambda$ and vary $i$ in $(i,1,\lambda)$. Distinct second operands must have first index in the support of row $\lambda$. With $b,q<a$ this requires $a$ such indices. For sufficiency, [Wide.lean](InfiniteCM/Wide.lean) chooses a bijection $U:I\to\Lambda\times I\times G$ with $P_{\lambda j}\ne0$ whenever $U(j)=(\lambda,k,g)$. Distinct incident representatives for $\Lambda\times I$ supply enough indices for each label. Assign unused columns to any incident row.

Next choose permutations $\sigma_i$ of $\Lambda$ so that for each $\lambda,\mu$ there are $a$ indices $i$ with $\sigma_i(\lambda)=\mu$. The proof indexes swaps of two row labels with $a$ repetitions. This gives bijections $F_\lambda:I\to\Lambda\times I\times G$ whose first coordinate at $i$ is $\sigma_i(\lambda)$. For $x=(i,g,\lambda)$ write $F_\lambda(i)=(\mu,k,t)$, $j=U^{-1}(\lambda,k,g)$ and $p=P_{\lambda j}$. Select

$$y=(j,p^{-1}t,\mu),\qquad z=(i,gt,\mu).$$

From $y$ recover $\lambda,k,g$ using $U(j)$, then $t$ and $i$. From $z$ recover $\lambda$ using $\sigma_i^{-1}$, then $t$ and $g$. These inverse formulas are checked in `Wide.construct`. The opposite orientation follows by the input interchange above.

### Equal infinite index sizes and a smaller group

**Necessity.** Fix deleted columns $J$ and suppose there are fewer than $c$ eligible pairs in the first deletion test. Choose $c$ distinct values of $\mu$ and, for every fixed $i$, consider the products $(i,1,\mu)$ at those values. If all their second operands used indices outside $J$, the first operands would supply $c$ distinct eligible pairs. Thus for each $i$ some second operand uses $J$. Those operands, all distinct, would inject $I$ into a set of cardinality $|J|\,q\,c<\kappa$. This is impossible. Apply the same argument after interchanging the inputs. See [Capacity.lean](InfiniteCM/Capacity.lean).

**Sufficiency.** Index $I$ and $\Lambda$ by the initial ordinal of $\kappa$. The square at stage $t$ consists of cells whose two index ranks are at most $t$, including every group label. It is complete when every such cell has been used in each coordinate. Consider matchings with the following property at **every incomplete square**.

* Each selected triple has at least one coordinate inside the square.
* Each output row and each output column of rank at least $t$ contains at most one selected triple.

Unions of chains preserve the property. In particular, a square still incomplete in a union was incomplete in each member, and any two triples in the union occur together in one member. Choose a maximal such matching. At an incomplete square it has size less than $\kappa$ by the first condition and injectivity in the three coordinates. These are [`thin_max` and `small`](InfiniteCM/Frontier.lean).

Suppose all earlier squares are complete. Fill the outstanding products in row $t$ strictly before the corner, then in column $t$ including the corner. In the row step, delete all second-operand column indices already used in the old matching or earlier in this batch. There are fewer than $\kappa$ of them. The old matching occupies at most one first-operand label $(\lambda,g)$ in this row. The batch is well-ordered by its own initial cardinal ordinal. At each step the first deletion test gives more labels than those blocked by that one old triple and the earlier batch choices. In the formal proof the requested cardinal is the cardinality of the entire requested set for that batch plus one. Choose a fresh label and a compatible undeleted $j$, then solve $gP_{\lambda j}h=k$ for the prescribed output label $k$. The column step is dual. Excluding the corner from the row step keeps the new column sparse until its turn. See [Extend.lean](InfiniteCM/Extend.lean).

Now fill missing first operands in the square, assigning fresh output columns. Fill missing second operands using fresh output rows. These steps use nonempty support in each row and column. They preserve sparsity outside the enlarged square. Every new triple touches that square, so the conditional requirements persist for every later incomplete square. The enlargement contradicts maximality if the square was incomplete. Well-founded induction and coverage of all cells finish [`balanced_sufficient`](InfiniteCM/Balanced.lean).

### Two support patterns

For these [examples](InfiniteCM/Examples.lean) $I=\Lambda=\mathbb N$ starting at zero, with group identity at supported positions.

* The cross $\lambda=0$ or $i=0$ meets every row and column. A complete mapping exists exactly when $G$ is infinite.
* The pattern $i=\max(\lambda-1,0)$ admits a complete mapping for every finite $G$. There is no injective choice of a supported column for every row, since rows zero and one both require column zero.

## Principal factors

Let $J(x)$ be the class of all $y$ with $S^1yS^1=S^1xS^1$. Use the [paper's convention on p. 12](https://arxiv.org/pdf/2608.25092v1#page=12). The factor $J(x)^0$ adjoins a new absorbing zero and replaces products leaving the class by that zero.

**Gluing and two converse criteria.** If every factor admits a complete mapping, then $S$ does. Restrict the two permutations at each factor to its nonzero class and take disjoint unions. For the converse it suffices to exclude an injective $u:\mathbb Z\to S$ with

$$S^1u(n+1)S^1\subseteq S^1u(n)S^1\quad(n\in\mathbb Z)$$

and strict inclusion from $0$ to $1$. Indeed both $x\mapsto xf(x)$ and $y\mapsto f^{-1}(y)y$ are permutations that can only decrease principal ideals. A strict drop would give a two-sided orbit of distinct elements through that drop. Thus both preserve classes, as does $f$, permitting restriction. With all classes finite, it is enough to exclude a two-sided chain of principal ideals strict at every step. In an injective descent one can then extract such a chain by leaving each finite class in both directions. See [Factors.lean](InfiniteCM/Factors.lean) and [Chains.lean](InfiniteCM/Chains.lean).

**Counterexample.** For any meet semilattice $L$ give $L\times C_2$ the product $(s,a)(t,b)=(s\wedge t,a\mathbin{\mathrm{xor}}b)$. This is a commutative inverse semigroup. Its classes are levels and every factor is isomorphic to $C_2$ with zero adjoined, which fails the complete mapping test.

Take $L=\mathbb Z$ and let $p(n)$ denote parity. The following choice works globally.

$$f(n,0)=(n+1,p(n)),\qquad f(n,1)=(n-1,1-p(n)).$$

The products are $(n,p(n))$ and $(n-1,p(n))$, respectively. The formal proof verifies explicit inverses for both permutations. In contrast a greatest level forces the two outputs at that level to use both input bits in each operand there, yielding equal XORs. Thus $L=\mathbb N$ with its order reversed gives the opposite outcome. A bijection between the level sets matches the principal factors including multiplicities. No preservation of the order between different classes is asserted. See [`same_factors_different_outcomes`](InfiniteCM/Factors.lean).
