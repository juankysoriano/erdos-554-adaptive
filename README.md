# Adaptive covers and the multicolour triangle Ramsey number

**Juan Soriano (@juankysoriano), project lead** · 20 December 2026

Mathematics, Lean proofs, checks and text by OpenAI Codex (GPT-6).

[Note II (PDF)](paper/iterated.pdf) · [Note I (PDF)](paper/adaptive.pdf) · [Verification guide](review/README.md) · [Replay](evidence/replay.txt) · [Version 1.1.0](https://github.com/juankysoriano/erdos-554-adaptive/releases/tag/v1.1.0)

## Result

For an absolute $c>0$ and all sufficiently large $k$ we prove

$$
R_k(K_3)\ \ge\ \left(c\sqrt{\frac{k}{\log k\,\log\log k}}\right)^k .
$$

Here $R_k(F)$ is the least order forcing a monochromatic copy of $F$ in every edge-colouring of the complete graph using at most $k$ colours.

The key is a two-player game. Each player knows one assignment of arrival times and guesses the other. Guesses precede the arrivals at each time. Each label can be guessed only once along a history. With $j$ possible times, $O(j\log\log j)$ labels per player guarantee a hit on **every pair** of assignments. In particular, this covers histories with all arrivals at a single time.

For example, a player can predict the third position on a list by guessing each eligible label at the third entry of its own list of times. The recorded symbol is then a position, shared across many possible outcomes. [Note II](paper/iterated.pdf) combines this observation with separate rules for very large arrivals.

## Scope

This is a **partial result** for [Erdős Problem 554](https://erdosproblemaday.com/problem/554). The comparison with the five-cycle remains open here. The triangle limit in [Problem 183](https://erdosproblemaday.com/problem/183) was already known to be infinite.

The palette construction comes from [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). The [earlier history argument](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/erdos-554-odd-cycle-ratios/triangle.md) in Cinna Davis's collection gives a denominator $(\log k)^3$. [Note I](paper/adaptive.pdf) replaces it by $\log k$ and [Note II](paper/iterated.pdf) by $\sqrt{\log k\,\log\log k}$. The [original release](https://github.com/juankysoriano/erdos-554-adaptive/releases/tag/v1.0.0) is unchanged. The two notes use feedback on both sides. A static hat game has different information constraints.

For fixed $n\ge3$ the bound of [Axenovich et al.](https://arxiv.org/abs/2510.17981) already gives a vanishing ratio for $C_{2n+1}$ when combined with the earlier history argument. For $n=2$ the [five-cycle bound](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/erdos-554-odd-cycle-ratios/five.md) still leaves a logarithmic gap between the bases.

## Independent checks

Erdős Problem a Day rated the [first note **PARTIAL**](https://erdosproblemaday.com/submission/hcsgzd). The AI reviewer replayed the Lean proof of the colouring step and checked the parameter arithmetic. The reviewer found no gap in the written preparation argument and requested a formal proof of a finite preparation lemma. The report concerns [v1.0.0](https://github.com/juankysoriano/erdos-554-adaptive/releases/tag/v1.0.0).

**Response in v1.1.0.** [Finite Lemma 6 of Note I](lean/Family.lean) is now formalized in Lean. The proof constructs a family of disjoint pairs of reserved sets. Every allowed pair of lists has a common slot providing distinct representatives for both lists. The [proof guide](review/README.md#finite-lemma-6-of-note-i) gives the finite hypotheses, the counting argument and the remaining written steps.

## Verification

Both proofs are written out. **Lean covers part of each proof.**

- In [Note II](paper/iterated.pdf) the [transfer theorem](lean/Iterated.lean) assumes the stated game bound. Separate Lean modules prove the tree count, short-list rule, weighted Hall allocation and deterministic rule for two large arrivals. The sampling estimates and combination of rules in the game are written arguments.
- In [Note I](paper/adaptive.pdf) the [combined theorem](lean/Result.lean) assumes finite preparation data with explicit numerical bounds. From these inputs Lean constructs the word tables, implements the predictions, proves the covering property, builds a colouring and proves the asymptotic transfer.

With Lean 4.34.1, the pinned Mathlib dependency and Python 3.10 or later, run from this directory

```sh
lake exe cache get
lake --wfail build
python3 verify.py --fresh
```

[Verification guide](review/README.md) gives the parameter map, shorter checks and audit scope. The finite Python examples use only the standard library.

## Credit and reuse

Juan Soriano initiated and directs this project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, Lean code, examples and manuscripts. Separate Codex work reviewed the arguments. There is no claim of external peer review or priority. Dated references, corrections and independent checks are welcome.

Use [CITATION.cff](CITATION.cff) for the release and retain the contribution statement. Software is under [Apache-2.0](LICENSE). The articles, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE).
