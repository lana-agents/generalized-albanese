# generalized-albanese

Generalized Albanese varieties for normal-crossings complements.

## Status

**Partial: the punctured-curve case, at the level of points, characters and fundamental
groups.** Everything below is sorry- and axiom-free (`lake build --wfail`); the scope decision,
with what is formalised, what is an interface and what is out of reach, is in
[`Blueprint.md`](Blueprint.md).

* `GeneralizedAlbanese/Boundary/Divisor.lean`: boundary divisors, the character lattice
  `Div⁰_D` of the boundary torus, `Hom(Div⁰_D, M) ≅ (D → M) ⧸ M`, `Div⁰_D` free of rank `#D - 1`.
* `GeneralizedAlbanese/Boundary/Torus.lean`: split tori `Hom(X, A^×)` represented by `R[X]`,
  the boundary torus and `1 → A^× → (A^×)^D → T_Y(A) → 1`.
* `GeneralizedAlbanese/Pi1/SurfaceGroup.lean`, `Pi1/SurfaceAbelianization.lean`: the surface
  group `Π_{g,n}` of a punctured curve; `Π_{g,n}^ab ≅ ℤ^{2g} × ℤ^n/ℤ` is torsion-free and sits in
  `0 → ℤ^n/ℤ → Π_{g,n}^ab → Π_{g,0}^ab → 0`; for characters,
  `0 → Hom(Π_{g,0}, M) → Hom(Π_{g,n}, M) → {f | ∑ f = 0} → 0`, and with `M = ℤ` the quotient is
  `Div⁰_D`.
* `GeneralizedAlbanese/Pi1/Profinite.lean`: the same sequence for continuous characters with
  finite values of any `CuspidalPresentation` (an explicit interface standing for
  `π₁ᵉᵗ(Y_k̄) ≅ Π̂_{g,n}`), and the profinite completions as an instance.
* `GeneralizedAlbanese/Curve/GeneralizedJacobian.lean`: the generalized Jacobian of a punctured
  curve on `k`-points, `0 → T_Y(k) → J_D(k) → J(k) → 0`, and `J(k) ≅ Pic⁰(Z)` under the moving
  lemma, relative to an explicit divisor-theory interface (`CurveDivisorData`,
  `BoundaryEvaluation`).
* `GeneralizedAlbanese/Curve/ProjectiveLine.lean`: `ℙ¹` over an algebraically closed field with
  any finite set of cusps (affine ones and possibly `∞`) satisfies that interface, and
  `J_D(k) ≅ T_Y(k)` for `Y = ℙ¹ ∖ D`.
* `GeneralizedAlbanese/Curve/EllipticCurve.lean`: an elliptic curve `E` over an algebraically
  closed field, with any finite set of cusps (possibly containing the origin), satisfies that
  interface (divisor theory of `elliptic-curves`; approximation theorem via the Chinese
  remainder theorem in `k[E]`); `J(k) ≅ E(k)` and `Pic⁰(E) ≅ E(k)` through Mathlib's
  `Point.toClass`, compatible with `[Q] - [R] ↦ Q - R`; hence the exact sequence
  `0 → T_Y(k) → J_D(k) → E(k) → 0` for `Y = E ∖ D`.
* `GeneralizedAlbanese/Boundary/TateTwist.lean`: `T_X(A)[n] ≅ Hom(X, μ_n(A))`, and Galois
  automorphisms act on `T_X[n]` and `T_X[p^∞]` through the (mod `n`, resp. `p`-adic)
  cyclotomic character: `T_Y[n] ≅ Hom(Div⁰_D, ℤ/n(1))`, `T_p(T_Y) ≅ Hom(Div⁰_D, ℤ_p(1))`.

Not formalised (see `Blueprint.md` for the precise missing infrastructure): the Albanese /
generalized Jacobian as algebraic groups and their universal property (needs Picard schemes,
abelian and semi-abelian varieties), the higher-dimensional normal-crossings case (needs
Néron–Severi groups and algebraic equivalence), the comparison theorem `π₁ᵉᵗ(Y_k̄) ≅ Π̂_{g,n}`
itself (needs the topology of punctured surfaces), and the Galois action on `π₁` identifying
inertia at the cusps with `Ẑ(1)` (needs the arithmetic fundamental group of a curve over a
non-closed field with its outer Galois action).

No lana-agents repository depends on this one: `iut` and its pinned lana-agents
dependencies do not `require` it.

## Goals

Formalise generalized Albanese varieties for complements of normal-crossings divisors.

For a smooth projective variety `Z` and a normal-crossings divisor `D`, with `Y = Z ∖ D`, construct the semi-abelian Albanese extension

```
0 → T_Y → Alb(Y) → Alb(Z) → 0
```

identify the character group of `T_Y` with the subgroup of boundary divisors algebraically equivalent to zero, prove the universal property and base-change/functoriality, and establish the comparison with the maximal torsion-free abelian quotient of the geometric étale fundamental group.

This corresponds to the standard theory reviewed in *Topics in Absolute Anabelian Geometry I*, Appendix, especially Proposition A.8.

## Established sources

* Serre, *Morphismes universels et variété d'Albanese*.
* FGA.
* Bosch–Lütkebohmert–Raynaud, *Néron Models*.
* Barbieri-Viale–Srinivas; Szamuely–Spiess.

## Related repositories

Intended as an input to the anabelian machinery of `iut`; not used by it.

## Layout

Lean 4 project pinned to `leanprover/lean4:v4.32.0` with Mathlib at `v4.32.0`
(commit `81a5d25`) and
[`lana-agents/elliptic-curves`](https://github.com/lana-agents/elliptic-curves) pinned at commit
`8e2b208` (same Mathlib commit; only the ~40 modules imported by `Curve/EllipticCurve.lean` are
built).
Library sources live under `GeneralizedAlbanese/`, and every file must be imported from
the root module `GeneralizedAlbanese.lean`.

```bash
lake exe cache get                       # fetch the Mathlib build cache
lake build                               # build the library
lake exe mk_all --lib GeneralizedAlbanese --git   # regenerate the root module after adding files
```

## Validation

`.orchestra/` tells the agent harness how to prepare the environment and how to
check that a change is complete:

* `before.sh` warms the Mathlib build cache before work starts.
* `validation.sh` checks the worktree is clean, that every `.lean` file is
  imported (`mk_all --check`), and that everything builds with warnings as
  errors (`lake build --wfail`).

Run it locally with `bash .orchestra/validation.sh`.

## Tracker

Work is tracked in taxis: [#16](https://taxis.lana.merten.dev/issues/16)

License: Apache 2.0 (see LICENSE).

## For agents: fast local builds

`lake exe cache get` only covers Mathlib; compiling the other dependencies (and this
repository) from source is slow and can run out of memory. After every successful build of
`main`, CI publishes the remaining build outputs (this repository and its non-Mathlib
dependencies) as the public release `lake-cache-<key>`, where the key hashes
`lake-manifest.json` and `lean-toolchain`. Instead of `lake exe cache get`, run

```bash
scripts/fetch-lake-cache.sh
```

It runs `lake exe cache get`, downloads and extracts the matching release with `curl` (no
token; needs `xz`), and then reports, via `lake build --no-build`, the modules that are not up
to date: normally only the modules changed on the current branch, which `lake build` then
rebuilds. Rerunning it is cheap. If the branch changed `lake-manifest.json` or
`lean-toolchain`, the newest release is used with a warning, and dependencies at other
revisions are rebuilt. See the comment at the top of the script for options.
