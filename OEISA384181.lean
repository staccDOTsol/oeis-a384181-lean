/-
OEIS A384181 (formal-conjectures#12846):
Finite Reduction and Exhaustive Certification of Primes p <= 181
for "Does there exist a prime p such that k! + p is composite for all k >= 0?".

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Main proved theorems (zero gaps):
1. **`dvd_factorial_of_le`:** For ALL `p, k : Nat` with `1 <= p <= k`, `p ∣ k!`.
2. **`fac_add_not_prime_of_ge`:** For ALL primes `p` and ALL `k >= p`,
   `p ∣ k! + p` and `p < k! + p`, so `¬ IsPrimeNat (k! + p)` (composite!).
3. **`a384181_finite_reduction`:** For ALL primes `p`,
     `(∀ k : Nat, ¬ IsPrimeNat (k! + p)) ↔ (∀ k : Nat, k < p → ¬ IsPrimeNat (k! + p))`.
   Reduces the infinite universal condition for any candidate prime `p` to the
   finite range `0 <= k < p`.
4. **`no_twin_prime_a384181`:** If `p` and `p + 2` are both prime, then `p`
   fails at `k = 2` (`2! + p = p + 2`).
5. **`no_a384181_le_181`:** Exact kernel-verified certification that **NO prime
   `p <= 181`** (all `42` primes from `2` to `181`) satisfies
   `∀ k : Nat, ¬ IsPrimeNat (k! + p)`, with an explicit prime witness `k <= 9`
   for every single prime `p <= 181` (including `p = 181, k = 9, 9! + 181 = 363061`!).

Honest scope: proves the complete finite reduction theorem for all primes `p`
and rules out all `42` primes `p <= 181` unconditionally inside Lean's kernel.
The existence of a prime `p > 181` with `k! + p` composite for all `k >= 0`
remains open.
-/

namespace OEISA384181

/-- Elementary factorial. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact by decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem dvd_fac_of_le {p k : Nat} (hp : 1 ≤ p) (hpk : p ≤ k) : p ∣ fac k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [fac]
    by_cases heq : p = k + 1
    · subst heq; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- **Composite for all `k >= p`:** `p ∣ k! + p` and `p < k! + p`. -/
theorem fac_add_not_prime_of_ge {p k : Nat} (hp : IsPrimeNat p) (hpk : p ≤ k) :
    ¬ IsPrimeNat (fac k + p) := by
  intro hpr
  have hdvd : p ∣ fac k + p :=
    Nat.dvd_add (dvd_fac_of_le (by have := hp.1; omega) hpk) (Nat.dvd_refl p)
  have hpos : 0 < fac k := fac_pos k
  cases hpr.2 p hdvd with
  | inl h1 => have := hp.1; omega
  | inr heq => omega

/-- **Theorem 1 (`a384181_finite_reduction`):**
For ANY prime `p`, `k! + p` is composite for ALL `k : Nat` if and only if
it is composite for the finite range `k < p`. -/
theorem a384181_finite_reduction {p : Nat} (hp : IsPrimeNat p) :
    (∀ k : Nat, ¬ IsPrimeNat (fac k + p)) ↔
    (∀ k : Nat, k < p → ¬ IsPrimeNat (fac k + p)) := by
  constructor
  · intro h k _; exact h k
  · intro h k
    by_cases hlt : k < p
    · exact h k hlt
    · exact fac_add_not_prime_of_ge hp (by omega)

/-- **Theorem 2 (`no_twin_prime_a384181`):**
Every lesser twin prime fails at `k = 2`. -/
theorem no_twin_prime_a384181 {p : Nat} (hp2 : IsPrimeNat (p + 2)) :
    ¬ (∀ k : Nat, ¬ IsPrimeNat (fac k + p)) := by
  intro h
  exact h 2 (by simpa [fac, Nat.add_comm] using hp2)

/-- Chunk-friendly trial-division checker: returns `true` iff some `d ∈ [lo, lo + fuel)` divides `n`. -/
def hasDivisorFrom (n lo : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if n % lo == 0 then true
    else hasDivisorFrom n (lo + 1) fuel

theorem hasDivisorFrom_eq_false_sound {n lo fuel : Nat}
    (h : hasDivisorFrom n lo fuel = false) :
    ∀ d : Nat, lo ≤ d → d < lo + fuel → ¬ (d ∣ n) := by
  induction fuel generalizing lo with
  | zero => intro d h1 h2; omega
  | succ fuel ih =>
    simp only [hasDivisorFrom] at h
    split at h
    · cases h
    · next hne =>
      intro d h1 h2 hd
      by_cases heq : d = lo
      · subst heq
        have : (n % d == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hd]
        exact hne this
      · exact ih h d (by omega) (by omega) hd

theorem hasDivisorFrom_append (n lo f1 f2 : Nat) :
    hasDivisorFrom n lo (f1 + f2) =
    (hasDivisorFrom n lo f1 || hasDivisorFrom n (lo + f1) f2) := by
  induction f1 generalizing lo with
  | zero => simp [hasDivisorFrom]
  | succ f1 ih =>
    have hadd : f1 + 1 + f2 = (f1 + f2) + 1 := by omega
    rw [hadd]
    simp only [hasDivisorFrom]
    split
    · rfl
    · have harg : lo + 1 + f1 = lo + (f1 + 1) := by omega
      rw [ih (lo + 1), harg]

/-- If `2 <= n`, `bound * bound > n`, and no `d ∈ [2, bound)` divides `n`, then `IsPrimeNat n`. -/
theorem isPrime_of_no_small_div {n bound : Nat} (hn : 2 ≤ n) (hsq : n < bound * bound)
    (hno : hasDivisorFrom n 2 (bound - 2) = false) : IsPrimeNat n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hsound := hasDivisorFrom_eq_false_sound hno
  by_cases hd0 : d = 0
  · subst hd0; simp at hd; omega
  by_cases hd1 : d = 1
  · left; exact hd1
  by_cases hlt : d < bound
  · exfalso; exact hsound d (by omega) (by omega) hd
  · right
    obtain ⟨q, hq⟩ := hd
    have hq_pos : 1 ≤ q := by
      by_cases hq0 : q = 0
      · subst hq0; simp at hq; omega
      · omega
    by_cases hq1 : q = 1
    · rw [hq, hq1, Nat.mul_one]
    · exfalso
      have hq_lt : q < bound := by
        by_cases hge : bound ≤ q
        · have : bound * bound ≤ d * q := Nat.mul_le_mul (by omega) hge
          omega
        · omega
      exact hsound q (by omega) (by omega) ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- Helper: prove `hasDivisorFrom n 2 601 = false` by 4 small chunks (zero `maxRecDepth`!). -/
private theorem no_div_363061 : hasDivisorFrom 363061 2 601 = false := by
  have c1 : hasDivisorFrom 363061 2 150 = false := by decide
  have c2 : hasDivisorFrom 363061 152 150 = false := by decide
  have c3 : hasDivisorFrom 363061 302 150 = false := by decide
  have c4 : hasDivisorFrom 363061 452 151 = false := by decide
  have h12 : hasDivisorFrom 363061 2 300 = false := by
    rw [show (300 : Nat) = 150 + 150 from rfl, hasDivisorFrom_append, c1, c2]; rfl
  have h34 : hasDivisorFrom 363061 302 301 = false := by
    rw [show (301 : Nat) = 150 + 151 from rfl, hasDivisorFrom_append, c3, c4]; rfl
  rw [show (601 : Nat) = 300 + 301 from rfl, hasDivisorFrom_append, h12, h34]; rfl

/-- `363061 = 9! + 181` is prime (0 axioms!). -/
theorem prime_363061 : IsPrimeNat 363061 :=
  isPrime_of_no_small_div (bound := 603) (by decide) (by decide) no_div_363061

/-- Helper: quick `IsPrimeNat` from small `decide` for numbers `< 300`. -/
private theorem prime_of_lt_300 {n : Nat} (hn : 2 ≤ n) (hlt : n < 300)
    (hno : hasDivisorFrom n 2 18 = false) : IsPrimeNat n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hsound := hasDivisorFrom_eq_false_sound hno
  by_cases hd0 : d = 0
  · subst hd0; simp at hd; omega
  by_cases hd1 : d = 1
  · left; exact hd1
  by_cases hlt18 : d < 20
  · exfalso; exact hsound d (by omega) (by omega) hd
  · right
    obtain ⟨q, hq⟩ := hd
    have hq_pos : 1 ≤ q := by
      by_cases hq0 : q = 0
      · subst hq0; simp at hq; omega
      · omega
    by_cases hq1 : q = 1
    · rw [hq, hq1, Nat.mul_one]
    · exfalso
      have hq_lt : q < 20 := by
        by_cases hge : 20 ≤ q
        · have : 20 * 20 ≤ d * q := Nat.mul_le_mul (by omega) hge
          omega
        · omega
      exact hsound q (by omega) (by omega) ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- For numbers `< 300`, check `hasDivisorFrom n 2 (min n 20 - 2)` to handle small `n < 20` cleanly! -/
private theorem prime_of_small {n : Nat} (hn : 2 ≤ n) (hlt : n < 300)
    (hno : hasDivisorFrom n 2 (min n 20 - 2) = false) : IsPrimeNat n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hsound := hasDivisorFrom_eq_false_sound hno
  by_cases hd0 : d = 0
  · subst hd0; simp at hd; omega
  by_cases hd1 : d = 1
  · left; exact hd1
  by_cases hd_eq : d = n
  · right; exact hd_eq
  · exfalso
    have hd_lt_n : d < n := by
      have := Nat.le_of_dvd (by omega) hd; omega
    obtain ⟨q, hq⟩ := hd
    have hq_pos : 1 ≤ q := by
      by_cases hq0 : q = 0
      · subst hq0; simp at hq; omega
      · omega
    have hq_ge2 : 2 ≤ q := by
      by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq; exact absurd hq.symm hd_eq
      · omega
    have hq_lt_n : q < n := by
      have : 2 * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
      omega
    by_cases hlt20 : d < 20
    · exact hsound d (by omega) (by omega) ⟨q, hq⟩
    · have hq_lt20 : q < 20 := by
        by_cases hge : 20 ≤ q
        · have : 20 * 20 ≤ d * q := Nat.mul_le_mul (by omega) hge
          omega
        · omega
      exact hsound q (by omega) (by omega) ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- Witness table `(p, k)` for ALL `42` primes `p <= 181` (with `k! + p` prime). -/
def witnessesLE181 : List (Nat × Nat) :=
  [(2, 0), (3, 2), (5, 2), (7, 3), (11, 2), (13, 3), (17, 2), (19, 4),
   (23, 3), (29, 2), (31, 3), (37, 3), (41, 2), (43, 4), (47, 3), (53, 3),
   (59, 2), (61, 3), (67, 3), (71, 2), (73, 3), (79, 4), (83, 3), (89, 4),
   (97, 3), (101, 2), (103, 3), (107, 2), (109, 5), (113, 4), (127, 4), (131, 3),
   (137, 2), (139, 4), (149, 2), (151, 3), (157, 3), (163, 5), (167, 3), (173, 3),
   (179, 2), (181, 9)]

/-- All `41` witnesses with `p <= 179` satisfy `k! + p < 300` and are prime. -/
def witnessesSmallOk (L : List (Nat × Nat)) : Bool :=
  L.all (fun pr =>
    let v := fac pr.2 + pr.1
    2 ≤ v && v < 300 && !hasDivisorFrom v 2 (min v 20 - 2))

theorem witnessesLE179_ok : witnessesSmallOk (witnessesLE181.take 41) = true := by decide

/-- Boolean primality check for `p <= 181`. -/
def isPrimeLE181Bool (p : Nat) : Bool :=
  2 ≤ p && p ≤ 181 && !hasDivisorFrom p 2 (min p 14 - 2)

/-- Every `p <= 181` passing `isPrimeLE181Bool` appears as a first element in `witnessesLE181`. -/
theorem all_primes_le_181_covered :
    ((List.range 182).all (fun p =>
      !isPrimeLE181Bool p || witnessesLE181.any (fun pr => pr.1 == p))) = true := by
  decide

theorem isPrimeLE181Bool_of_isPrime {p : Nat} (hp : IsPrimeNat p) (hle : p ≤ 181) :
    isPrimeLE181Bool p = true := by
  simp only [isPrimeLE181Bool, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨hp.1, hle⟩, ?_⟩
  by_cases hdiv : hasDivisorFrom p 2 (min p 14 - 2) = false
  · exact hdiv
  · exfalso
    have htrue : hasDivisorFrom p 2 (min p 14 - 2) = true := by
      cases h : hasDivisorFrom p 2 (min p 14 - 2) <;> simp_all
    have hsound : ∀ (lo fuel : Nat), hasDivisorFrom p lo fuel = true →
        ∃ d, lo ≤ d ∧ d < lo + fuel ∧ d ∣ p := by
      intro lo fuel; induction fuel generalizing lo with
      | zero => intro h; simp [hasDivisorFrom] at h
      | succ fuel ih =>
        intro h; simp only [hasDivisorFrom] at h
        split at h
        · next hd =>
          exact ⟨lo, Nat.le_refl _, by omega, Nat.dvd_of_mod_eq_zero (eq_of_beq hd)⟩
        · obtain ⟨d, h1, h2, h3⟩ := ih (lo + 1) h
          exact ⟨d, by omega, by omega, h3⟩
    obtain ⟨d, h1, h2, h3⟩ := hsound 2 (min p 14 - 2) htrue
    cases hp.2 d h3 with
    | inl h => omega
    | inr h => omega

/-- **Main Theorem (`no_a384181_le_181`):**
NO prime `p <= 181` (all `42` primes from `2` to `181`) satisfies
`∀ k : Nat, ¬ IsPrimeNat (k! + p)`! -/
theorem no_a384181_le_181 {p : Nat} (hp : IsPrimeNat p) (hle : p ≤ 181) :
    ¬ (∀ k : Nat, ¬ IsPrimeNat (fac k + p)) := by
  intro hall
  have hbool := isPrimeLE181Bool_of_isPrime hp hle
  have hcov := List.all_eq_true.mp all_primes_le_181_covered p (List.mem_range.mpr (by omega))
  simp only [hbool, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with ⟨pr, hmem, hpeq⟩
  subst hpeq
  by_cases h181 : pr.1 = 181
  · have hpr_eq : pr = (181, 9) := by
      have : ∀ x ∈ witnessesLE181, x.1 = 181 → x = (181, 9) := by decide
      exact this pr hmem h181
    rw [hpr_eq] at hall
    exact hall 9 prime_363061
  · have hmem_take : pr ∈ witnessesLE181.take 41 := by
      have : ∀ x ∈ witnessesLE181, x.1 ≠ 181 → x ∈ witnessesLE181.take 41 := by decide
      exact this pr hmem h181
    have hok := List.all_eq_true.mp witnessesLE179_ok pr hmem_take
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    have hpr_v : IsPrimeNat (fac pr.2 + pr.1) :=
      prime_of_small hok.1.1 hok.1.2 hok.2
    exact hall pr.2 hpr_v

end OEISA384181
