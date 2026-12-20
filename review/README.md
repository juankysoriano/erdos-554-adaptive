# Verification guide

The proof of the triangle bound is in [adaptive.pdf](../paper/adaptive.pdf). The Lean statement [Adaptive.from_preparations](../lean/Result.lean) is conditional. It neither discharges the finite preparation hypothesis nor asserts the original odd-cycle conjecture.

## Local replay

Use the version in [lean-toolchain](../lean-toolchain) and the committed Lake manifest. Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the project root run

```sh
lake exe cache get
lake --wfail build
python3 verify.py
```

The cache command is optional with the required packages and oleans available. To replay all 13 local modules, including the audit, with fresh kernel environments use `python3 verify.py --fresh` after the build. It calls `lake env leanchecker --fresh -v` separately for each module. This can take several minutes. Replay checks compiled declarations with the same Lean kernel. It is not a second proof assistant.

The checker compares the axiom reports for 22 declarations to the expected standard axioms. It also checks the signature of the combined theorem, one split condition and two small numerical margins, then requires Lean to reject a wrong leaf count and an insufficient table margin.

## From the text to the source

| Article | Module | What is proved |
| --- | --- | --- |
| §2 | [Cover](../lean/Cover.lean) | A two-sided cover gives a safe rule between any pair of sufficiently separated blocks. |
| §2 | [Blocks](../lean/Blocks.lean), [Packing](../lean/Packing.lean) | The history invariant, triangle exclusion and a greedy packing estimate. |
| §2 | [Ramsey](../lean/Ramsey.lean), [Asymptotic](../lean/Asymptotic.lean) | The finite inequality and its asymptotic consequence assuming covers. |
| §3 | [Records](../lean/Records.lean) | Failure of prediction forces a full labelled tree with distinct leaves. |
| §3 | [Tables](../lean/Tables.lean), [Masked](../lean/Masked.lean) | Counting and simultaneous tables with eligible coordinate sets. |
| §§3, 5 | [Lift](../lean/Lift.lean), [Reading](../lean/Reading.lean) | Predict on streams, extend intended hits to causal rules, run the three tests in parallel. |
| §6 | [Assembly](../lean/Assembly.lean) | From finite preparation data and inequalities to a winning cover. |
| §7 | [Result](../lean/Result.lean), [Audit554](../lean/Audit554.lean) | Combined conditional theorem and audit. |

The conclusion asserts existence of a symmetric colour function on a finite vertex set, without a monochromatic triangle on three distinct vertices. The diagonal is irrelevant. This is the avoiding-order formulation. The forcing number exceeds the avoiding order. See also the [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/97187e02d96f55d5fd09fb0fc4fee7a98daafa40/FormalConjectures/ErdosProblems/554.lean). No open problem file is imported.

## The hypothesis to check by hand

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

## Finite examples

Run `python3 review/check.py` independently of Lean. It checks 34,048 lists, validates losing trees, exercises 782,336 stream readouts and 170,100 restricted-word choices, and tests every pair of assignments in a small two-time game. The last example constructs an explicit colouring on 90 histories and checks all 117,480 vertex triples. Removing the prediction constraint permits a monochromatic triangle. Other controls test repeat guesses, looking ahead and a missing side of the game.

These small examples test the rules. They do not address the asymptotic parameter estimates.
