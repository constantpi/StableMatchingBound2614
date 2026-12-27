# StableMatchingBound2614

StableMatchingBound2614 is a Lean 4 formalization of the strict $2.614^n$
upper bound from Nazeeh Abdul-Hadi's *Meeting times and an upper bound for
the number of stable matchings*.
[Preprint (Zenodo DOI)](https://doi.org/10.5281/zenodo.25296883) ·
[Manuscript (December 17, 2026 revision)](https://github.com/nazeeh111/open-mathematics/blob/6cb69402b48ca8ae73e7ab16942dfeb1383f3194/problems/irving-leather-power-of-two/delay/paper.pdf)

## Main Theorem

For every stable marriage instance with $n \ge 1$ men and $n$ women
and complete, strict preference lists, the number of stable matchings is
strictly less than $(1307/500)^n = 2.614^n$.

The theorem `StableMatchingBound2614.stableMatching_card_lt` is available
through `import StableMatchingBound2614`. The same file also proves the
strict bound for the maximum $M(n)$ over all instances of size $n$ in
`StableMatchingBound2614.maxStable_lt`. [Main.lean](StableMatchingBound2614/Main.lean)

```lean
import StableMatchingBound2614

#check (@StableMatchingBound2614.stableMatching_card_lt :
  ∀ {n : ℕ} (p : StableMatching.SMP n), 1 ≤ n →
    (Nat.card p.StableMatching : ℝ) < (1307 / 500 : ℝ) ^ n)
```

## Building

The project uses Lean `v4.33.1`, Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`, and StableMatchingLean
`v0.3.0`. The versions are recorded in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
[StableMatchingLean](https://github.com/constantpi/StableMatchingLean/tree/v0.3.0)

With Git and the Lean toolchain manager Elan available, run the following
from the repository root. [Elan](https://github.com/leanprover/elan)

```bash
lake build
```

## Verification

Run these checks from the repository root after building.

```bash
bash ./check-imports.sh
bash ./check-axioms.sh
bash ./check-main-theorem.sh
```

- Checks that every library source module is reachable from the root module.
  [check-imports.sh](check-imports.sh)
- Checks build diagnostics for unfinished proofs and audits the transitive
  axiom dependencies of the library's declarations. The allowed axioms are
  `propext`, `Classical.choice`, and `Quot.sound`.
  [check-axioms.sh](check-axioms.sh)
- Checks the exact type of `stableMatching_card_lt` and prints its axiom
  dependencies, the definitions of the objects being counted, and the key
  numerical certificate statements and their axiom dependencies.
  [check-main-theorem.sh](check-main-theorem.sh)

The GitHub Actions workflow builds the library and runs the same checks.
[CI workflow](.github/workflows/lean_action_ci.yml)

## License

This project is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
