# A quadratic counterexample to Banaji–Yu Question 5.11

**Jacob Branch · Research preprint**

Choose the base-eight digits independently from $\{-1,0,1\}$ with equal probabilities. Let $X$ be the resulting number, and let $\nu$ be the law of $X+X^2$. At every frequency $64^n$,

$$
\operatorname{Re}\widehat{\nu}(64^n)\ \ge\ \tfrac12(4/9)^n.
$$

The input measure is Ahlfors–David regular and has lower correlation dimension $s=\log 3/\log 8>1/2$. The quadratic graph has positive curvature. Question 5.11 asks whether one always has decay with exponent $s/2-\varepsilon$ for every $\varepsilon>0$. Taking $\varepsilon=s/2-1/4$ would give exponent $1/4$. The displayed lower bound rules it out. [Read the three-page paper (PDF)](quadratic-fourier-decay.pdf) · [TeX source](quadratic-fourier-decay.tex) · [Original question](https://arxiv.org/html/2503.07508v3#S5.Thmthm11)

## Why these frequencies work

Split $X$ into its first $n$ digits and its remaining tail. At frequency $64^n$, two large terms in the quadratic phase become integers. They contribute exactly one to the complex exponential. Averaging over each prefix digit leaves a nonnegative factor. Its conditional mean over the next tail digit is at least $4/9$, even though successive factors share digits. This gives the lower bound at every scale.

The result concerns the specified image measure. Whether its support admits a different measure with full Fourier dimension, and what happens for the middle-thirds example in the authors’ discussion, are separate questions. [Scope of the question](https://arxiv.org/html/2503.07508v3#S5.SS4)

## Check the proof

The unconditional Lean theorem `CantorTransfers.Quadratic.question511_counterexample` verifies the hypotheses and the failure of the proposed exponent for the same measure and map. [Exact statement and proof](proof/BY511Endpoint.lean) · [Ball estimates](proof/BY511Regular.lean) · [Fourier estimate for the infinite digit law](proof/QuadraticLaw.lean)

Install Git, Python 3, and [Elan](https://github.com/leanprover/elan). From the repository root run

```sh
cd proof
lake exe cache get
python replay.py
```

The verifier checks the source hashes and all nine dependency revisions, builds the seven local modules in an empty directory, and runs Lean’s kernel checker on the final theorem. It also runs the two finite arithmetic checks. The compiler is Lean 4.33.1 with mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The final theorem uses the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Dependency lock](proof/lake-manifest.json) · [Source hashes](proof/SHA256SUMS) · [Build transcript](verification.log)

Build the PDF with `tectonic quadratic-fourier-decay.tex` from the repository root. Jacob Branch used OpenAI Codex to develop the argument, write the manuscript, and formalize the proof.
