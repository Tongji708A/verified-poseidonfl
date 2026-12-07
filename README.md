# Verified POSEIDON Multiparty Lattice Federated Neural Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-poseidonfl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-poseidonfl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *POSEIDON: Privacy-Preserving Federated Neural Network Learning* by Sinem Sav, Apostolos Pyrgelis, Juan R. Troncoso-Pastoriza, David Froelicher, Jean-Philippe Bossuat, João Sá Sousa, and Jean-Pierre Hubaux (Network and Distributed System Security Symposium — NDSS 2021), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **POSEIDON** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `K`-Party Collective RLWE Public-Key Linearity (`CollectiveKeyAggregation.lean`)**: Proves `∑_{i < K} (-a * s i + e i) = -a * (∑_{i < K} s i) + (∑_{i < K} e i)` over `[CommRing R]`.
- **Alternating-Packing (`AP`) Layer-to-Layer Alignment (`AlternatingPackingRotateSum.lean`)**: Proves `log_2 d` power-of-two SIMD rotations reduce per-layer homomorphic rotations from `O(d_out · log d_in)` down to `O(log d_in + log d_out)` with zero intermediate unpacking!
- **`(K - 1)`-Collusion-Resistant Distributed Decryption (`DistributedSmudgingDecrypt.lean`)**: Proves `c_0 + ∑_{i < K} (c_1 * s i + sm i)` cancels `-a * (∑ s i)` cleanly while preserving `s_{honest}` secrecy against `K - 1` corrupted hospitals.
- **Unsmudged Partial-Decryption Secret-Key Recovery Attack Counterexample (`PoseidonFLSoundnessExtractor.lean`)**: Machine-checks why omitting fresh smudging noise `e_K^{smudge}` in multiparty RLWE decryption is catastrophic: knowing ciphertext noise `e_{ct}` (e.g., on an attacker-crafted ciphertext!) lets `K - 1` colluders compute `(m + e_{ct}) - (c_0 + ∑_{i < K-1} c_1 s_i) = c_1 · s_K` with **zero error**, exposing `s_K` via linear division!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| POSEIDON's `K`-hospital Multiparty RLWE/CKKS collective public key `pk_1 = ∑_{i=1}^K (-a · s_i + e_i) = -a · (∑ s_i) + ∑ e_i` under ideal secret key `s_agg = ∑_{i=1}^K s_i` — NO single hospital or aggregator holds `s_agg`! | `collective_public_key_matches_sum_of_secret_keys`, `collective_encryption_absorbs_aggregate_secret`, `k_minus_1_colluders_blind_to_aggregate_secret_key`, `public_key_size_independent_of_hospital_count_K`, `additive_ciphertext_aggregation_across_hospitals` | [`CollectiveKeyAggregation.lean`](VerifiedPoseidonFL/CollectiveKeyAggregation.lean) |
| POSEIDON's *Alternating Packing (`AP`)* matrix-vector multiplication across neural layers: alternating row-packed and column-packed SIMD ciphertexts so `log_2(n)` homomorphic Rotate-and-Sum foldings align directly with the next layer's packing without expensive re-packing! | `alternating_packing_strictly_fewer_rotations`, `tree_rotate_and_sum_folds_2_pow_k_slots_in_k_rotations`, `concrete_4096_simd_slots_folded_in_12_rotations`, `layer_layout_parity_alternates_row_col_row`, `batch_packing_amortizes_mini_batch_B_in_one_ciphertext` | [`AlternatingPackingRotateSum.lean`](VerifiedPoseidonFL/AlternatingPackingRotateSum.lean) |
| Collective `K`-out-of-`K` key-switch / decryption `c_0 + ∑_{i=1}^K (c_1 · s_i + e_i^{smudge}) = m + e_{ct} + ∑ e_i^{smudge}` protecting individual secret keys `s_i` against `K - 1` colluding parties! | `finset_mul_sum_range`, `collective_smudged_decryption_identity`, `bounded_smudging_noise_preserves_rounded_ckks_precision`, `all_K_hospitals_required_for_decryption`, `collective_key_switch_reencrypts_to_querier_pkQ`, `honest_smudge_masks_partial_share` | [`DistributedSmudgingDecrypt.lean`](VerifiedPoseidonFL/DistributedSmudgingDecrypt.lean) |
| Zero-smudging-noise RLWE secret-key extraction attack counterexample (if Hospital `K` outputs raw `h_K = c_1 · s_K` WITHOUT smudging noise `e_K^{smudge}` when `K - 1` colluding hospitals know `m` and `e_{ct}`, the adversary recovers `c_1 · s_K` EXACTLY and extracts Hospital `K`'s secret key `s_K`!!) | `zero_smudging_noise_exposes_exact_noiseless_secret_key_multiple_to_colluders`, `concrete_integer_division_extracts_exact_honest_secret_key_when_unsmudged`, `nonzero_smudging_noise_foils_exact_division_key_extraction`, `unencrypted_fedavg_exposes_model_weights_at_every_epoch` | [`PoseidonFLSoundnessExtractor.lean`](VerifiedPoseidonFL/PoseidonFLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Omitting Smudging Noise `e_i^{smudge}` in Multiparty FHE Decrypts Correctly Yet Leaks the Honest Party's Secret Key! ([`PoseidonFLSoundnessExtractor.lean`](VerifiedPoseidonFL/PoseidonFLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Functional unit tests pass even if `e_i^{smudge} = 0` (`c_0 + ∑ c_1 s_i = m + e_{ct} ≈ m`)! Why does POSEIDON require large smudging noise `σ_{smudge} ≫ σ_{ct}`?
   - **Our Solution**: In a malicious/active query where a colluding hospital encrypted `m` itself, the attacker *already knows* the encryption randomness and exact `e_{ct}`! Without `e_K^{smudge}`, subtracting known `m + e_{ct}` from the final sum exposes exact noiseless `c_1 · s_K`, breaking RLWE into trivial noiseless linear algebra!
2. **Row-to-Column Parity Flip Across Consecutive Neural Layers ([`AlternatingPackingRotateSum.lean`](VerifiedPoseidonFL/AlternatingPackingRotateSum.lean))**:
   - **Open Problem During Verification**: Row-packed `[W] × colVec` naturally outputs a column-replicated vector, requiring costly slot-permutation matrices if every weight layer uses row packing.
   - **Our Solution**: Alternating `(RowPacked W_1, ColPacked W_2, RowPacked W_3, ...)` turns the output layout of layer `ℓ` directly into the required input layout of layer `ℓ + 1`!

## Scope

This repository mechanizes POSEIDON's multiparty RLWE collective key aggregation, Alternating Packing (`AP`) rotation complexity, `K`-out-of-`K` smudged collective decryption, and unsmudged partial-decryption key-recovery counterexamples.

## Axiom Audit

[`VerifiedPoseidonFL/Audit/Axioms.lean`](VerifiedPoseidonFL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPoseidonFL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_poseidonfl,
  author       = {Xu, Hao},
  title        = {{Verified POSEIDON}: A {Lean~4} Formalization of Multiparty CKKS Collective Public-Key Aggregation, Alternating Packing Matrix-Vector Inner-Product Folding, (N-out-of-N) Distributed Smudging Decryption, and Single-Party Partial-Decryption Key-Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-poseidonfl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *POSEIDON: Privacy-Preserving Federated Neural Network Learning* by Sinem Sav, Apostolos Pyrgelis, Juan R. Troncoso-Pastoriza, David Froelicher, Jean-Philippe Bossuat, João Sá Sousa, and Jean-Pierre Hubaux (Network and Distributed System Security Symposium — NDSS 2021). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
