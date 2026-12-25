# Erdős Problem #727 (`k = 2`) — Lean 4 Formalization

Unconditional proof that `((n + 2)!)^2 ∣ (2 * n)!` for infinitely many `n : ℕ` (in fact `≫ X^{1/2}` solutions `n ≤ X`), using the quadratic family:

```
n(t)     = 264 * t^2 + 178 * t + 12
n(t) + 1 = (12 * t + 1) * (22 * t + 13)
n(t) + 2 = 2 * (12 * t + 7) * (11 * t + 1)
```

## Module Structure

| Module | Contents | Status |
| :--- | :--- | :--- |
| `Erdos727/Basic.lean` | Polynomial identities, resultant coprimality (`p > 100`), CRT existence of `t0`, Kummer/Legendre bridge, `p = 2` carries | Complete (0 `sorry`s) |
| `Erdos727/LargePrimes.lean` | Large-prime lemma (`p^2 ≥ 4096 * t`, `p > 100`): 0 exceptions for `L1, L3` and for `L2, L4` when `p % 11 ∉ {1, 10}` | Complete (0 `sorry`s) |
| `Erdos727/Hensel.lean` | Hensel bijection mod `p^m` and exact base-`p` digit counting on full blocks | Complete (0 `sorry`s) |
| `Erdos727/ExponentialSums.lean` | Discrete Fourier inversion on `ZMod p`, exact quadratic Gauss sum modulus `√p`, geometric-series `ℓ₁` bounds, 2D Gauss-sum and `m`-digit block bounds | Drafted for CI |
| `Erdos727/Mertens.lean` | Two classical analytic number theory inputs: Mertens' theorem on `[T^α, T^β]` and Mertens' theorem in APs mod `11` | Isolated `sorry` stubs (not yet in Mathlib4 v4.38.0-rc2) |
| `Erdos727/Main.lean` | Final union bound (`0.9318 < 1`) and `theorem erdos_727_k2` | Drafted for CI |

## Running Verification in the Cloud (GitHub Actions)

```bash
git remote add origin https://github.com/<your-username>/<your-repo>.git
git branch -M main
git push -u origin main
```

Every push runs `.github/workflows/lean.yml` on `ubuntu-latest` (16 GB RAM):
1. Installs `elan` matching `lean-toolchain`
2. Runs `lake exe cache get`
3. Runs `lake build`
4. Prints `#print axioms Erdos727.erdos_727_k2` so every remaining axiom / `sorryAx` is transparently visible.
