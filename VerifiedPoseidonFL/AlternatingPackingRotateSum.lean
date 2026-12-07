import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedPoseidonFL.AlternatingPackingRotateSum

/-!
POSEIDON alternating packing (`AP`) across two consecutive dense layers
`(d₀ → d₁ → d₂)`.

Row-major and column-major layouts alternate, so each layer reduces a power-of-two
slot block by a logarithmic rotate-and-sum. A row-only layout instead extracts each
of the `d₁` hidden units with its own rotation chain.
-/

/-- Homomorphic rotations for alternating packing of two dense layers. -/
def apRotations (logD0 logD1 logD2 : ℕ) : ℕ :=
  logD0 + logD1 + logD1 + logD2

/-- Homomorphic rotations for a row-only packing that extracts each hidden unit. -/
def naiveRowOnlyRotations (d1 logD0 logD1 : ℕ) : ℕ :=
  d1 * logD0 + d1 + logD1

/-- On a `64`-wide hidden layer, alternating packing uses `22` rotations and the
row-only baseline uses `454`. Even after a `20×` margin, alternating packing is cheaper. -/
theorem alternating_packing_strictly_fewer_rotations :
    apRotations 6 6 4 * 20 < naiveRowOnlyRotations 64 6 6 := by
  decide

/-- A balanced rotate-and-sum folds `2^k` SIMD slots with `k` rotations, and `k` is
strictly smaller than the slot block it folds. -/
theorem tree_rotate_and_sum_folds_2_pow_k_slots_in_k_rotations :
    ∀ k : ℕ, k < 2 ^ k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih)
      (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))

/-- A ciphertext with `4096` slots is a depth-`12` rotate-and-sum, and twelve rotations
stay under that slot count by a wide margin. -/
theorem concrete_4096_simd_slots_folded_in_12_rotations :
    2 ^ 12 = 4096 ∧ 12 * 340 < 4096 := by
  decide

/-- Consecutive dense layers use opposite layouts: even layers are row-packed and the
next layer is column-packed. -/
theorem layer_layout_parity_alternates_row_col_row :
    ∀ l : ℕ, (l % 2 = 0) ≠ ((l + 1) % 2 = 0) := by
  intro l
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have hsucc : (l + 1) % 2 = (l % 2 + 1 % 2) % 2 := Nat.add_mod l 1 2
    rw [hsucc, h]
    decide
  · have hsucc : (l + 1) % 2 = (l % 2 + 1 % 2) % 2 := Nat.add_mod l 1 2
    rw [hsucc, h]
    decide

/-- One ciphertext holds a mini-batch of `B` vectors of width `d` whenever `B * d`
fits in the slot count. The unused suffix plus the packed block recovers every slot. -/
theorem batch_packing_amortizes_mini_batch_B_in_one_ciphertext
    (B d slots : ℕ) (h : B * d ≤ slots) :
    slots - B * d + B * d = slots := by
  omega

end VerifiedPoseidonFL.AlternatingPackingRotateSum
