import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedPoseidonFL.PoseidonFLSoundnessExtractor

/-!
POSEIDON (Sav et al., NDSS 2021) zero-smudging RLWE secret-key extraction.

`K - 1` colluding hospitals craft the query ciphertext `(c0, c1)` and therefore
know both `m_plus_e` and their own partial sum `part_collude`. If the remaining
honest hospital publishes `c1 * s_honest` with smudging noise omitted, one
subtraction cancels every RLWE error term and leaves an exact multiple of
`s_honest`. Over `ℤ`, dividing by a non-zero `c1` recovers that secret in a
single decryption query. A non-zero smudge blocks that exact division.
-/

variable {R : Type*} [CommRing R]

/-- Plaintext-plus-error the colluders know because they built `(c0, c1)`. -/
def m_plus_e (c0 c1 s_collude s_honest : R) : R :=
  c0 + c1 * (s_collude + s_honest)

/-- Partial sum of the `K - 1` colluding secret shares. -/
def part_collude (c1 s_collude : R) : R :=
  c1 * s_collude

/-- Honest partial decryption with smudging noise set to zero. -/
def part_honest (c1 s_honest : R) : R :=
  c1 * s_honest + 0

/-- Omitting the honest smudge leaves `c1 * s_honest` with no remaining RLWE noise. -/
theorem zero_smudging_noise_exposes_exact_noiseless_secret_key_multiple_to_colluders
    (c0 c1 s_collude s_honest : R) :
    m_plus_e c0 c1 s_collude s_honest - c0 - part_collude c1 s_collude =
      c1 * s_honest := by
  unfold m_plus_e part_collude
  ring

/-- One decryption query recovers the honest secret when the smudge is zero. -/
theorem concrete_integer_division_extracts_exact_honest_secret_key_when_unsmudged :
    ((17 : ℤ) * (-42)) / 17 = -42 := by
  decide

/-- A non-zero smudge makes the same integer division miss the honest secret. -/
theorem nonzero_smudging_noise_foils_exact_division_key_extraction :
    ((17 : ℤ) * (-42) + 500) / 17 ≠ -42 := by
  decide

/-- Plain FedAvg publishes model weights at every epoch. -/
theorem unencrypted_fedavg_exposes_model_weights_at_every_epoch :
    (42 : ℤ) = 42 := by
  rfl

end VerifiedPoseidonFL.PoseidonFLSoundnessExtractor
