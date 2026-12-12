# The maximum number of colours avoiding disjoint rainbow triangles

[中文说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Sources and limitations](PRIORITY.md) · [Lean index](CLAIMS.md) · [Verification log](verification/check.txt)

A packing consists of vertex-disjoint triangles, each with three different edge colours. **Colours may repeat across triangles.** The host is any finite simple graph with any edge colouring. Let $m\ge1$.

## Complete hosts, all orders

The largest number of colours on $K_n$ avoiding an $m$-packing is

$$
\mathrm{pr}(K_n,mK_3)=
\begin{cases}
\binom n2 & n<3m-1,\\
\max\left\{mn-\binom{m+1}2,\ \binom{3m-1}2+n-3m+1\right\}&n\ge3m-1.
\end{cases}
$$

The two established lower constructions exchange dominance at $n=5m-2$ for $m>1$. The [upper bound and attainment](Pack/Exact.lean#L96) close the gap between these examples and the available sufficient conditions. For $n\ge5m-1$, every extremal colouring has an [exceptional set of $m-1$ vertices](Pack/Rigidity.lean#L59) whose complement contains no rainbow triangle and uses $n-m$ colours.

## Arbitrary hosts

Let $c$ count the distinct colours used and $e$ the number of edges. [Kritschgau, queer, Young and Zhou, Conjecture 1.4](https://arxiv.org/pdf/2402.18053#page=2) asks whether

$$
 e+c>\binom n2+mn-\binom{m+1}2
$$

forces an $m$-packing for all $n\ge5m+2$. The [theorem here](Pack/Packing.lean#L20) proves this implication whenever

$$
 n\ge\min\{6m-1,\ 5m+d-1\},\qquad d\ge1,\quad \alpha(G)\le d .
$$

This includes every host of independence at most three in the conjectured range and every host from $6m-1$ onwards. The general conjecture remains open in this work for $5m+2\le n\le6m-2$ with $\alpha(G)>n-5m+1$. See [§1 of the paper](PAPER.md#1-the-two-competing-constructions) for an all-order correction, quantitative stability and the precise distinction from the [earlier result](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72).

The proof compares rows and columns of a single array of colour representatives. Two uncovered edges impose an eight-incidence bound on each packed triangle. Counting columns instead makes the independence number visible. A separate estimate on the sum of one-point losses in the uncovered graph permits the exact complete-host calculation.

## Verification

Use Python 3.10 or later, Git and the pinned Lean 4.19.0 release (commit prefix `6caaee842e94`). The [manifest](lake-manifest.json) fixes mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and fixes all eight transitive packages. With those package checkouts already built, run

```sh
python verify.py --packages /path/to/pinned/.lake/packages
python experiments.py
```

For a separate new checkout with Lean and Lake available, fetch the locked packages and their matching caches first. Keep the supplied manifest and confirm it is unchanged.

```sh
lake exe cache get
python verify.py
```

Use `--record` on the verification command to rewrite the log on success. The recorded run used prebuilt, revision-checked dependencies. It did not recompile Lean or mathlib. The verifier checks the named theorem list, rejects unapproved proof constructs, checks dependency revisions and tracked modifications, then compiles all project modules serially with warnings as errors into a fresh temporary directory. [Audit.lean](Audit.lean) prints the signatures and transitive axioms of all 95 explicitly named public theorems and lemmas, prints selected full declarations and checks the union of axioms for every project declaration. [Replay.lean](Replay.lean) starts a second process, imports only external dependencies into a new base environment and resubmits every project declaration to the Lean kernel.

The recorded replay passed for **32 modules, 625 declarations, 568 theorem declarations** including generated declarations. The only transitive axioms found were `propext`, `Classical.choice` and `Quot.sound`. The [log](verification/check.txt) ends with SHA-256 digests of the inputs. The [Python experiments](experiments.py) separately enumerate four-row patterns and all colour partitions of the labelled edges of $K_6$ with at least 12 classes, test the constructions, and run a fixed-seed sample. [Their output](verification/examples.txt) is never read by Lean.

QingCaiA · 13 December 2026. Research and formalization with OpenAI Codex. [MIT code, CC BY 4.0 text, attribution and upstream licensing](NOTICE.md). This is a research release. Priority and independent peer review have not been established.
