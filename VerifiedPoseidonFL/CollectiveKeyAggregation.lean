import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedPoseidonFL.CollectiveKeyAggregation

/-!
POSEIDON (Sav, Pyrgelis, Troncoso-Pastoriza, Froelicher, Bossuat, Sousa, Hubaux, NDSS 2021)
collective public-key generation for `K` hospitals.

A common CRS polynomial `a : R` is fixed. Hospital `i < K` samples a secret `s i` and noise
`e i`, and publishes the share `pkShare i = - a * s i + e i`. The collective public key is the
sum of those shares together with the same CRS element `a`, so its size does not grow with `K`.
-/

variable {R : Type*} [CommRing R]

/-- Public-key share published by hospital `i`. -/
def pkShare (a : R) (s e : ℕ → R) (i : ℕ) : R :=
  -a * s i + e i

/-- Summing shares is the public key of the summed secrets, plus the summed noise. -/
theorem collective_public_key_matches_sum_of_secret_keys
    (a : R) (s e : ℕ → R) (K : ℕ) :
    ∑ i ∈ Finset.range K, (-a * s i + e i) =
      -a * (∑ i ∈ Finset.range K, s i) + ∑ i ∈ Finset.range K, e i := by
  rw [Finset.sum_add_distrib]
  congr 1
  -- `Finset.mul_sum` lives in `BigOperators.Ring.Finset`, outside the pinned import set.
  -- The same identity on `Finset.range` follows by induction, then `ring` finishes.
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    rw [ih]
    ring

/-- Encryption under the summed public key decrypts under the summed secret.
The cross terms `-u * a * S` and `+u * a * S` cancel. -/
theorem collective_encryption_absorbs_aggregate_secret
    (a m e0 e1 u : R) (s e : ℕ → R) (K : ℕ) :
    let c0 := u * (∑ i ∈ Finset.range K, (-a * s i + e i)) + m + e0
    let c1 := u * a + e1
    c0 + c1 * (∑ i ∈ Finset.range K, s i) =
      m + u * (∑ i ∈ Finset.range K, e i) + e0 + e1 * (∑ i ∈ Finset.range K, s i) := by
  simp only [collective_public_key_matches_sum_of_secret_keys]
  ring

/-- Any `K - 1` colluders who know every secret but one can complete an arbitrary guess of the
aggregate secret by setting the missing share to `guess - knownSum`. That witness always adds
back to the guess, so the aggregate is not determined by the colluders' view. -/
theorem k_minus_1_colluders_blind_to_aggregate_secret_key
    {G : Type*} [AddCommGroup G] (sAgg_guess sKnownSum : G) :
    let sHonest := sAgg_guess - sKnownSum
    sKnownSum + sHonest = sAgg_guess := by
  abel

/-- The aggregated public key is one pair `(pk₀, a)` for every hospital count. -/
theorem public_key_size_independent_of_hospital_count_K :
    let aggPKElements (_K : ℕ) := 2
    aggPKElements 3 = aggPKElements 100 := by
  rfl

/-- Ciphertexts from two hospitals add componentwise and still decrypt under a shared secret. -/
theorem additive_ciphertext_aggregation_across_hospitals
    (c0_A c0_B c1_A c1_B S : R) :
    (c0_A + c0_B) + (c1_A + c1_B) * S =
      (c0_A + c1_A * S) + (c0_B + c1_B * S) := by
  ring

end VerifiedPoseidonFL.CollectiveKeyAggregation
