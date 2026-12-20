# Adaptive covers and the multicolour triangle Ramsey number

**Juan Soriano (@juankysoriano), project lead** · 20 December 2026

Mathematics, Lean proofs, checks and text by OpenAI Codex (GPT-6).

[Article (PDF)](paper/adaptive.pdf) · [TeX](paper/adaptive.tex) · [Verification guide](review/README.md) · [Replay](evidence/replay.txt) · [Version 1.0.0](https://github.com/juankysoriano/erdos-554-adaptive/releases/tag/v1.0.0)

## Result

For an absolute $c>0$ and all sufficiently large $k$ we prove

$$
R_k(K_3)\ \ge\ \left(\frac{c\sqrt{k}}{\log k}\right)^k .
$$

Here $R_k(F)$ is the least order forcing a monochromatic copy of $F$ in every edge-colouring of the complete graph using at most $k$ colours.

The key is a two-player game. Each player knows one assignment of arrival times and guesses the other. Guesses precede the arrivals at each time. Each label can be guessed only once along a history. With $j$ possible times, $O(j\log j)$ labels per player guarantee a hit on **every pair** of assignments. In particular, this covers histories with all arrivals at a single time.

For example, after a player sees the first $K$ labels of the other assignment, that prefix selects a partition of the player's own labels. The other player already knew the partition at time one. Both players can therefore use it without exchanging a message.

## Scope

This is a **partial result** for [Erdős Problem 554](https://erdosproblemaday.com/problem/554). The comparison with the five-cycle remains open here. The triangle limit in [Problem 183](https://erdosproblemaday.com/problem/183) was already known to be infinite.

The palette construction comes from [OpenAI, Chapter 9](https://cdn.openai.com/pdf/ten-proofs-oai.pdf). The [earlier history argument](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/erdos-554-odd-cycle-ratios/triangle.md) in Cinna Davis's collection gives a denominator $(\log k)^3$. The article replaces it by $\log k$. Both arguments use information from earlier arrivals. The new game allows feedback on both sides. A static hat game has different information constraints.

For fixed $n\ge3$ the bound of [Axenovich et al.](https://arxiv.org/abs/2510.17981) already gives a vanishing ratio for $C_{2n+1}$ when combined with the earlier history argument. For $n=2$ the [five-cycle bound](https://github.com/1337isnot1337/solved-conjectures/blob/d1f6b6026bf600cc730547dfcf244f7b195c28ce/results/erdos-554-odd-cycle-ratios/five.md) still leaves a logarithmic gap between the bases.

## Verification

The [seven-page article](paper/adaptive.pdf) contains the proof. The Lean development is **partial**. Its [combined theorem](lean/Result.lean) assumes the existence of finite preparation data with explicit numerical bounds. The witness, mask and partition estimates and the construction of these data are supplied by the article. From these inputs Lean constructs the word tables, implements the predictions, proves the covering property, builds a colouring and proves the asymptotic transfer.

With Lean 4.34.1, the pinned Mathlib dependency and Python 3.10 or later, run from this directory

```sh
lake exe cache get
lake --wfail build
python3 verify.py --fresh
```

[Verification guide](review/README.md) gives the parameter map, shorter checks and audit scope. The finite Python examples use only the standard library.

## Credit and reuse

Juan Soriano initiated and directs this project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, Lean code, examples and manuscript. Separate Codex work reviewed the arguments. There is no claim of external peer review or priority. Dated references, corrections and independent checks are welcome.

Use [CITATION.cff](CITATION.cff) for the release and retain the contribution statement. Software is under [Apache-2.0](LICENSE). The article, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE).
