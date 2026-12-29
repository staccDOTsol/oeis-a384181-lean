> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a384181-lean

Standalone zero-import Lean `4.37.1` proof of the complete finite reduction theorem and exhaustive kernel-verified exclusion of all `42` primes `p <= 181` for [OEIS A384181](https://oeis.org/A384181) ([google-deepmind/formal-conjectures#12846](https://github.com/google-deepmind/formal-conjectures/pull/12846)):

> Does there exist a prime `p` such that `k! + p` is composite for every `k >= 0`?

## Proved theorems (zero gaps)

1. **`fac_add_not_prime_of_ge`:** For all primes `p` and all `k >= p`, `p | k! + p` and `p < k! + p`, so `k! + p` is composite.
2. **`a384181_finite_reduction`:** For all primes `p`, `(forall k, ~IsPrimeNat (k! + p)) <-> (forall k < p, ~IsPrimeNat (k! + p))`, reducing the infinite universal condition to the finite range `0 <= k < p`.
3. **`no_twin_prime_a384181`:** Every lesser twin prime fails at `k = 2` (`2! + p = p + 2`).
4. **`prime_363061`:** Chunked kernel proof (4 trial-division blocks over `[2, 603)`, zero `maxRecDepth`) that `9! + 181 = 363061` is prime.
5. **`no_a384181_le_181`:** Exhaustive kernel-verified proof ruling out all `42` primes `p <= 181` using explicit prime witnesses `k <= 9` (`41` primes have `k! + p < 300`; `p = 181` uses `k = 9`).

## Honest scope

- **Proved:** Complete finite reduction theorem for all primes `p` and exhaustive exclusion of all `42` primes `p <= 181` inside Lean's kernel.
- **Open:** Existence of a prime `p > 181` such that `k! + p` is composite for all `k >= 0` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA384181.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `no_twin_prime_a384181`, `witnessesLE179_ok`, and `all_primes_le_181_covered` use `0` axioms; `fac_add_not_prime_of_ge`, `a384181_finite_reduction`, `prime_363061`, and `no_a384181_le_181` all strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
