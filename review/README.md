# Verification guide

[Note II](../paper/iterated.pdf) improves the bound in [Note I](../paper/adaptive.pdf). Both articles supply hypotheses for conditional Lean theorems. Neither proves the five-cycle comparison.

## Local replay

Use the version in [lean-toolchain](../lean-toolchain) and the committed Lake manifest. Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the project root run

```sh
lake exe cache get
lake --wfail build
python3 verify.py
```

The cache command is optional with the required packages and oleans available. To replay all 22 local modules, including the audit, with fresh kernel environments use `python3 verify.py --fresh` after the build. It calls `lake env leanchecker --fresh -v` separately for each module. This can take considerable time. Replay checks compiled declarations with the same Lean kernel. It is not a second proof assistant.

The checker compares the axiom reports for 47 declarations to the expected standard axioms. It also checks the signatures of both transfers and finite Lemma 6, a node count, a split condition and the numerical margins. It requires Lean to reject a wrong leaf count, an incorrect mask weight and an insufficient table margin.

## Note II · Short records

| Section | Module | What is proved |
| --- | --- | --- |
| §2 | [Iterated](../lean/Iterated.lean) | The stronger bound follows from covers on at most $Cs\log\log s$ labels for all sufficiently large $s$. |
| §4 | [Short](../lean/Short.lean) | Select conflict-free hits on records with at least $2h$ readable events when fewer than $2^h$ records are listed. |
| §§4–5 | [Compact](../lean/Compact.lean) | Count complete losing trees by choosing an unordered sibling set at each internal node. Deduce a finite survivor criterion. |
| §§4, 7 | [Allocation](../lean/Allocation.lean) | Assign disjoint representatives with integer weights, then bound the total bad weight under the expansion assumption. |
| §7 | [Giant](../lean/Giant.lean) | The local line strategies force a hit at the true pair of arrival times, given expansion, exception and budget bounds. |

Review the following steps in the written argument.

1. In §§3–6 check the hierarchy of constants, active sets, readability of events and failure bounds for both record types. Many histories can share a record. The survival trials must be independent across distinct records in each list.
2. In §§7–8 check existence of expanded arrays and the split into separate reserves on each side. In the late game one player learns the prefix after the threshold and only guesses later times. The other player knows that prefix before play.
3. In §§9–10 the eligibility test for listed signals uses only the prefix part of the mask. The survivor list tested before play takes a union over all suffix masks of adequate size.
4. In §§11–12 the backup uses only the designated second half of the alphabet. The estimated failure probability includes all possible reserves. The two schedules in the last reserve are alternatives selected by the player's own word.

These arguments supply the game premise in [Iterated](../lean/Iterated.lean). The finite colouring and parameter transfer from that premise are formal proofs. Separate examples in [iterated.py](iterated.py) enumerate 66,048 survivor sets, 36,944 short lists, 12,288 weighted families and 574,900 pairs of inputs to the large-arrival rule. The script checks 576 pairs that require two consecutive levels of escalation on both sides. Negative controls test repeated labels, forbidden labels and disabled escalation.

## Note I · Adaptive covers

| Article | Module | What is proved |
| --- | --- | --- |
| §2 | [Cover](../lean/Cover.lean) | A two-sided cover gives a safe rule between any pair of sufficiently separated blocks. |
| §2 | [Blocks](../lean/Blocks.lean), [Packing](../lean/Packing.lean) | The history invariant, triangle exclusion and a greedy packing estimate. |
| §2 | [Ramsey](../lean/Ramsey.lean), [Asymptotic](../lean/Asymptotic.lean) | The finite inequality and its asymptotic consequence assuming covers. |
| §3 | [Records](../lean/Records.lean) | Failure of prediction forces a full labelled tree with distinct leaves. |
| §3 | [Tables](../lean/Tables.lean), [Masked](../lean/Masked.lean) | Counting and simultaneous tables with eligible coordinate sets. |
| §4 | [Tilt](../lean/Tilt.lean), [Margins](../lean/Margins.lean), [Reserve](../lean/Reserve.lean), [Family](../lean/Family.lean) | Finite Lemma 6, including the Hall tests, disjoint masks and simultaneous list bound. |
| §§3, 5 | [Lift](../lean/Lift.lean), [Reading](../lean/Reading.lean) | Predict on streams, extend intended hits to causal rules, run the three tests in parallel. |
| §6 | [Assembly](../lean/Assembly.lean) | From finite preparation data and inequalities to a winning cover. |
| §7 | [Result](../lean/Result.lean), [Audit554](../lean/Audit554.lean) | Combined conditional theorem and audit. |

The conclusion asserts existence of a symmetric colour function on a finite vertex set, without a monochromatic triangle on three distinct vertices. The diagonal is irrelevant. This is the avoiding-order formulation. The forcing number exceeds the avoiding order. See also the [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/97187e02d96f55d5fd09fb0fc4fee7a98daafa40/FormalConjectures/ErdosProblems/554.lean). No open problem file is imported.

### Finite Lemma 6 of Note I

The [v1.0.0 review](https://erdosproblemaday.com/submission/hcsgzd) asked whether a finite preparation step could be checked in Lean. In v1.1.0, [§4 of Note I](../paper/adaptive.pdf#page=4) has a separate proof in [Family.lean](../lean/Family.lean). The declaration is `Adaptive.Reserve.lemma_six`. Its proof counts colourings directly and uses a different tail estimate from the paper. The PDF of Note I is unchanged.

**What to instantiate.** Let $I$ be all indexed witnesses, including their times, and let $J$ be all signals. For each witness take its set of labels in $D$. For each signal take its $K$ distinct labels, forgetting their times only when forming its neighbourhood. Two signals with different times still have different indices. The lists are sets of indices and need no order. The finite theorem assumes

* $d\ge16$ and $320U\le K$,
* the expansion in Lemma 5 for every nonempty set of at most $L$ indices, and
* $(1+|I|)^L(1+|J|)^U<2^m$.

The result gives $m$ pairs of disjoint sets, each using at most $d/4$ labels in total. For every choice of the two lists a single pair admits both injections. Slots may repeat and oversized draws are replaced by two empty sets.

**Counting argument.** In [Tilt](../lean/Tilt.lean) each of the $d$ labels receives one of 32 colours. Colours zero and one mark the two reserves. For $r$ specified labels and one specified colour, the average of $2^{-X}$ over all assignments is $(63/64)^r$, where $X$ counts matches. Thus the fraction with fewer than $l$ matches is at most $2^l(63/64)^r$. Giving weight two to either mark bounds the fraction of oversized pairs by $1/4$.

[Margins](../lean/Margins.lean) bounds the sum over all witness subsets of size $l$ by $16^{-l}$ using the expansion hypothesis, and the sum over signals by $1/8$. [Reserve](../lean/Reserve.lean) applies Hall's theorem and proves that at most half the assignments fail for a fixed pair of lists. [Family](../lean/Family.lean) encodes the lists with optional entries and invokes the simultaneous counting theorem in [Tables](../lean/Tables.lean). Its strict inequality accounts for every pair of lists.

**Substitution in the paper.** Take $m=j^3$. For large $j$, the witness count satisfies $|I|=jM\le j^{10^7}$, and $|J|\le (jd)^K$. The logarithm of the list count is $O(j\log^2 j+j^{17/20}\log j)=o(j^3)$. Since $U\le2j^{2/5}$, the condition $320U\le K$ holds for $j\ge640^{20}$. The expansion uses a real lower bound, equivalent to its ceiling for integer cardinalities.

The finite theorem assumes the expansion. Constructing the witnesses in Lemma 5, substituting the large parameters, proving the partition estimates of Lemma 7 and combining the data into the full preparation remain written steps. This lemma concerns Note I. The numbering in Note II is independent.

To inspect just this result after the build, run `lake env leanchecker --fresh -v Family`. To replay the four new modules separately use the loop below.

```sh
for mod in Tilt Margins Reserve Family
do
  lake env leanchecker --fresh -v "$mod" || exit 1
done
```

### The hypothesis to check by hand for Note I

Use $C'=10^{12}+1$ in `Prepared`. With $s=j$ and the article's other parameters, the Lean argument uses

| Lean | Article |
| --- | --- |
| `d, L` | $d,L$ |
| `n, m, r` | $4,B,\lceil j^{1/3}\rceil$ |
| `b` | $\lfloor d/4\rfloor$, the number of eligible coordinates used in the estimates |
| `a, p` | $10^{11},10^7$ |
| `h, u` | $jM$ and the number of mask pairs, respectively |

Thus `b` in the Lean budget is distinct from the witness size in Lemma 5. The common size is allowed because regular eligible sets contain at least $d/3$ coordinates. Choose any injection into each such set. For exceptional inputs take the reserve injection itself. The freshness requirement is imposed only on regular inputs.

1. For each fixed signal, use the partition of §5. Type I accepts any indexed witness entirely in its area at its time. Whenever the threshold in §5 is reached, such an index exists by Lemma 5. Allowing extra witnesses can only reduce the bad-signal list. Distinct representatives on short lists give `Reading.reps`. Extend each choice function outside its list arbitrarily.
2. For the other types, `Groups.Reads` requires strictly increasing event times and minimality after each preceding event. `Reading` also requires the three areas to be disjoint.
3. In `Preparation`, take `regular` to mean nonexceptional and `cut` to be the time of the last signal entry, using zero-based times. Use a fixed order on tied labels. Equal streams through that cut give identical signals and hence the same reading. The exceptional index is arbitrary on regular inputs.
4. For `Preparation.early`, form the given short list and the bad signals of the known stream. Lemmas 6 and 7 give a mask pair and disjoint representatives. Their named times form one word on the mask, completed arbitrarily on unused labels. It hits every listed exceptional input and every regular input without an accepted record.
5. The size estimates in §§4–6 imply the fields of [Budget](../lean/Reading.lean). These estimates and the preceding preparation steps remain mathematical inputs to the Lean theorem.

### Finite examples for Note I

Run `python3 review/check.py` independently of Lean. It checks 34,048 lists, validates losing trees, exercises 782,336 stream readouts and 170,100 restricted-word choices, and tests every pair of assignments in a small two-time game. The last example constructs an explicit colouring on 90 histories and checks all 117,480 vertex triples. Removing the prediction constraint permits a monochromatic triangle. Other controls test repeat guesses, looking ahead and a missing side of the game.

These small examples test the rules. They do not address the asymptotic parameter estimates.
