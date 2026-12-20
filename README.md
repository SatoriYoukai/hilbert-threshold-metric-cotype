# Hilbert threshold embeddings imply metric cotype two

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) answer
[Ding, Lee and Peres, Question 1.14](https://arxiv.org/pdf/1208.6088v5#page=5)
in the affirmative. A metric space with Hilbert threshold constant $D$
has metric cotype two with constant at most $20D$ in the sense of
[Mendel and Naor, Definition 1.1](https://arxiv.org/pdf/math/0506201v5#page=3).

For dimension $n$ put $q=2n3^n$. The proof works for every modulus
$m=qr$ with integer $r$ at least $32D^2 3^n q^{n+1}$.
The modulus is independent of the map of the torus. Its optimal growth
rate is not addressed.

## Proof

Choose one threshold from the short-step energy of the map.
Orthogonality controls the sum of squared coordinate increments of
suitable face averages of the Hilbert image. On a path with small local
errors, each threshold crossing consumes variation of a face average.
Move both endpoints by the same short vector. At every starting point,
at least half the vectors in a chosen box yield a path with small errors,
and the expected cost of moving the endpoints is controlled.

## Verification

The [Lean project](lean/README.md) proves the metric cotype assertion in
[`Threshold.ding_lee_peres`](lean/Threshold/Global.lean). The target may be
any real inner product space.

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and hyperref,
Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Threshold
lake env lean Audit.lean
~~~

A fresh PDF may have different metadata. The [audit](lean/Audit.lean)
prints the definitions, theorem type and axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed all proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
