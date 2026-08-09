# formal-complexity-theory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21857989.svg)](https://doi.org/10.5281/zenodo.21857989)

Lean 4 formalizations in circuit complexity and finite-group representation theory,
developed as one research program. Everything here builds with zero `sorry`; the public
theorems check out at the standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
unless noted in-file.

*(README prose is a factual stub and will be revised; the Lean files are the artifact.)*

## Main results

### Circuit complexity (`Playground/`, `barrington/`)

- **`AKKernel.lean`** — a machine-checked *conditional kernel* for TC⁰ ≠ NC¹: the
  Allender–Koucký amplification / separation criterion (Thm 11 / Cor 12.1 shape) for the
  S₅ word problem in a non-uniform layered threshold-circuit model, assembled so that
  `MissingLemma_L → TC0 ≠ NC1` is fully certified and the open content is isolated in a
  named `Prop`. Companion statement objects: `ChenTell.lean` (Chen–Tell-style criterion),
  `AvgMissingLemma.lean` (certified average-case → worst-case → separation chain),
  `ThresholdLayered.lean` / `ThresholdCircuits.lean` (the wire-additive layered model).
- **`NC1.lean`** — the easy direction: the S₅ word problem is in NC¹ (balanced product
  tree over a 7-bit encoding, with explicit depth/size bounds).
- **`barrington/`** (separate Lake project, Lean 4.32) — Barrington's theorem territory:
  width-5 permutation branching programs, the S₅ commutator AND-gadget, class-2/solvable
  obstructions (Barrington–Straubing–Thérien direction), Ramsey extractions.
  Independent concurrent mechanizations of the NC¹ ↔ width-5 equivalence exist
  (Timeroot/CircuitComp; SamuelSchlesinger/complexitylib); the representation-theoretic
  route and the Allender–Koucký layer above it are, to our knowledge, unique to this
  development.
- **`InterleavedSchur.lean`** — the L-INDEP decoupling theorem: for any scalar unit-disc
  modulation system over an irreducible unitary representation, the ordered-product
  correlation is bounded by `(|G|/√d)^|L|` with `L` an independent set of the support
  hypergraph (exact Fubini factorization + per-letter Schur contraction).
- **`SchurBound.lean`** — the Schur modulation bound `‖∑_g u(g)·⟨v, ρ(g)w⟩‖ ≤ |G|/√d`,
  with the matrix-coefficient (great) orthogonality relation derived from Schur's lemma
  along the way (see also `contrib/mathlib-great-orthogonality/`).

### Finite-group representation theory (`Playground/`)

- **The projective-abelianness classification, both directions machine-checked**: for
  every finite group and every irreducible unitary representation, the triangle
  functional attains the Schur ceiling iff the representation is projectively abelian,
  with value `1/√d` at attainment.
  - Gap/converse side: `GeneralConverse.lean` (+ bricks `AlignmentLemma.lean`,
    `ZeroFreeness.lean`, `QuadraticPhase.lean` — the exact quadratic-phase
    classification, Theorem-A iff, and the perfect-group converse).
  - Attainment side, all finite groups: `SymplecticClassification.lean` (Lagrangian
    decomposition for nondegenerate alternating ℂˣ-bicharacters on finite abelian
    groups — a finite Stone–von-Neumann-adjacent splitting), `CommonEigenvector.lean`,
    `GeneralAttainment.lean` (flat pair built inside the given representation; no
    cocycle normalization needed).
  - Instances and families: `HeisenbergPhase.lean` (3^{1+2}), `HeisenbergFamily.lean`
    (all cyclic Heisenberg groups, by `ring`), `SchrodingerFlat.lean` (the Schrödinger
    representation, unconditional irreducibility, ceiling attained exactly),
    `SchurCeiling.lean` (ceiling + flatness dichotomy).
- **`CommutatorDichotomy.lean`**, **`SolvableObstruction.lean`** — commutator-structure
  dichotomies feeding the complexity program.

### Supporting formalizations

`VectorLogic.lean`, `TensorLogic.lean`, `TruthPair.lean`, `FuzzyLogic.lean`,
`OperatorAlgebra.lean`, `Continuum.lean`, `GoldenRatio.lean`, `Walks.lean`,
`ThresholdDynamics.lean`, `TraceIdentifiability.lean`, `BooleanFactorization.lean`,
`TeachingDimension.lean`, `ProgramMinimization.lean` — vector-logic / tensor-logic
(Datalog-as-einsum) formalizations and smaller developments from the same program.

## Building

Root project (Lean 4.31.0, mathlib pinned in `lake-manifest.json`):

```
elan default $(cat lean-toolchain | sed 's/leanprover\///')
lake exe cache get
lake build
```

`barrington/` is its own Lake project (Lean 4.32) — build the same way from that
directory.

## Provenance

Development was AI-assisted (Claude), with every result machine-checked by Lean and
axioms audited via `#print axioms`.

## Citing

Archived at Zenodo: [DOI 10.5281/zenodo.21857989](https://doi.org/10.5281/zenodo.21857989)
(v0.1.0). Cite the DOI until an accompanying paper is available.

## License

Apache 2.0 (see `LICENSE`), matching the Lean/mathlib ecosystem.
