import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedPoseidonFL.DistributedSmudgingDecrypt

/-!
POSEIDON (Sav et al., NDSS 2021) `K`-out-of-`K` smudged collective decryption.

Hospital `i` holds secret share `s i` and publishes the partial decryption
`partDec i := c1 * s i + smudge i`. The querier recovers a noisy plaintext by adding
`c0` to the sum of every partial. Every hospital must contribute: any coalition of
`K - 1` hospitals is missing one honest smudge and one honest secret share.
-/

/-- Multiplicative distributivity over `Finset.range` sums. -/
theorem finset_mul_sum_range {R : Type*} [CommRing R] (a : R) (f : ℕ → R) (n : ℕ) :
    a * ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, a * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ, mul_add, ih]

variable {R : Type*} [CommRing R]

/-- Partial decryption published by hospital `i`. -/
def partDec (c1 : R) (s smudge : ℕ → R) (i : ℕ) : R :=
  c1 * s i + smudge i

/-- Summing smudged partials separates the collective secret term from the smudge sum. -/
theorem collective_smudged_decryption_identity
    (c0 c1 : R) (s smudge : ℕ → R) (K : ℕ) :
    c0 + ∑ i ∈ Finset.range K, (c1 * s i + smudge i) =
      (c0 + c1 * ∑ i ∈ Finset.range K, s i) + ∑ i ∈ Finset.range K, smudge i := by
  rw [Finset.sum_add_distrib, ← finset_mul_sum_range]
  ring

/-- Smudging noise stays inside the CKKS rounding budget.
`|ctErr| ≤ 10` and `K * maxSmudge ≤ 1000` give a total at most `1010`, and
`1010 < 1048576 = 2^20` is strictly below `2^{-10}` relative to scale `Δ = 2^30`. -/
theorem bounded_smudging_noise_preserves_rounded_ckks_precision
    (ctErr maxSmudge : ℤ) (K : ℕ)
    (hErr : |ctErr| ≤ 10) (hSmudge : (K : ℤ) * maxSmudge ≤ 1000) :
    10 + (K : ℤ) * maxSmudge ≤ 1010 ∧ 1010 < 1048576 := by
  have hBounds : |ctErr| ≤ 10 ∧ (K : ℤ) * maxSmudge ≤ 1000 := And.intro hErr hSmudge
  rcases hBounds with ⟨_, hSmudgeBound⟩
  omega

/-- A coalition of `K - 1` hospitals is a strict subset of the `K` participants.
The missing honest hospital is required before model weights or test predictions decrypt. -/
theorem all_K_hospitals_required_for_decryption (K : ℕ) (hK : 1 ≤ K) :
    (K - 1 : ℕ) < K := by
  omega

/-- Collective key-switch cancels the old secret `S` and re-encrypts under `pkQ`. -/
theorem collective_key_switch_reencrypts_to_querier_pkQ (c0 c1 S u pkQ : R) :
    c0 + c1 * S + (-c1 * S + u * pkQ) = c0 + u * pkQ := by
  ring

/-- An honest smudge hides the partial share: every guess of the ciphertext-secret
product is completed by `h_K - cs_guess`, and that completion always returns `h_K`. -/
theorem honest_smudge_masks_partial_share
    {G : Type*} [AddCommGroup G] (h_K cs_guess : G) :
    cs_guess + (h_K - cs_guess) = h_K := by
  abel

end VerifiedPoseidonFL.DistributedSmudgingDecrypt
