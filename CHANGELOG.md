# Changelog

## 2026-12-29T14:29:00Z

- Initial release of `oeis-a384181-lean`.
- Added `OEISA384181.lean` (`307` lines, `12,619` bytes, SHA256 `59790bcf91fd4b6fe966edcb36bcc4adb6842ba7aff49b4b3ad530023faeff4b`): standalone zero-import Lean `4.37.1` proof of the finite reduction theorem (`k < p`) and exhaustive exclusion of all `42` primes `p <= 181` for OEIS A384181 (`formal-conjectures#12846`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all `13/13` exported theorems strictly within `[propext, Classical.choice, Quot.sound]` (`no_twin_prime_a384181`, `witnessesLE179_ok`, `all_primes_le_181_covered` use `0` axioms).
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
