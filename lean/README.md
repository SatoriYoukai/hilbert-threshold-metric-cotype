# Threshold embeddings and metric cotype two in Lean 4

The entry point is [`Threshold.ding_lee_peres`](Threshold/Global.lean).
It proves the metric cotype assertion with constant $20D$ in
[the manuscript](../main.tex). The statement quantifies over
arbitrary metric spaces and real inner product spaces in independent
universes. Completeness of the target is unnecessary.

## Formal conventions

- [Basic.lean](Threshold/Basic.lean) defines `AtScale` with a nonexpansive map
  and lower bound $t/D$ on distances at least $t$. The map can depend on $t$.
  The torus is `Fin n → ZMod m` and the cube is `Fin n → Fin 3`.
  The digits $0,1,2$ encode $0,1,-1$. All averages are uniform.
  In `MetricCotypeTwo`, the typeclass `NeZero m` excludes zero moduli,
  and the even modulus is chosen after the dimension and before the map.
- [Bessel.lean](Threshold/Bessel.lean) and [Smooth.lean](Threshold/Smooth.lean)
  control the sum of squared increments of the face averages.
- [Path.lean](Threshold/Path.lean) implements the stopping rule by induction.
- [Box.lean](Threshold/Box.lean) bounds the endpoint movement and the
  local average of a nonnegative function.
- [Transfer.lean](Threshold/Transfer.lean) and [Axis.lean](Threshold/Axis.lean)
  bound the full second moment of each long jump.
- [Global.lean](Threshold/Global.lean) chooses a sufficiently large
  box side, adds the estimates and removes a positive slack in the energy.
  The formal conclusion asserts existence of an admissible modulus.

## Rebuild

[Lean 4.33.1](lean-toolchain), [Mathlib](lakefile.toml) and its
[dependencies](lake-manifest.json) are pinned. With Elan, Git, network
access and GNU Coreutils, run in this directory

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Threshold
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints the definitions, theorem type and axiom
dependencies. The only expected axioms are `propext`, `Classical.choice`
and `Quot.sound`.
