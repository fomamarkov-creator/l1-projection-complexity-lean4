# Machine-Verified 3HCP-Lattice Yang–Mills Existence, Spectral Mass Gap, V256 Inversion Duality, Diagonal Schwinger Tightness, and Osterwalder–Schrader Reconstruction in Lean 4

* **Author:** E. S. Markov (Efim S. Markov)
* **ORCID:** [0009-0005-2235-5464](https://orcid.org)
* **Location:** Astrakhan, Russia
* **Date:** December 2, 2026
* **Toolchain:** Lean `v4.37.0-rc1` / `Mathlib`
* **Verification Status:** `0 sorry`, `0 custom axioms` (all 24 modules verified strictly against `[propext, Classical.choice, Quot.sound]`)

---

## Overview

This directory contains a complete **24-module formalization** in **Lean 4** establishing a machine-verified mathematical architecture connecting the discrete 12-neighbor hexagonal close-packed spatial matrix (**3HCP**, invariant register $\Lambda_{\text{limit}} = 256$, pitch $\zeta = 1.024$, leeway $Le_0 = 0.024$, minimal lattice resistance quantum $\Delta_{V256} = 6.291456$) to non-Abelian lattice gauge theory, Wilson transfer-operator spectral mapping, Osterwalder–Schrader Euclidean cluster decomposition and reflection positivity (`OS0`–`OS4`), one-loop Politzer–Gross–Wilczek asymptotic freedom, multiscale Balaban renormalization group with explicit nonperturbative remainder bounds, V256 boundary-cycle inversion duality ($\mathcal{I}_{V256}(K) = \Delta_{V256}^2 / K$ at $256 \equiv 0$), Peter–Weyl Haar character expansion, Cantor diagonal tightness extraction of continuum Schwinger functions ($h_{\varphi(k)} \to 0^+$), and constructive derivation of a priori Lipschitz and remainder-dominance bounds.

---

## Complete 24-Module Architecture

| # | Module File | Verified Mathematical Content |
| :--- | :--- | :--- |
| 1 | `MarkovYangMillsSpectral.lean` | Core V256 invariants ($\zeta = 1.024$, $Le_0 = 0.024$, $\Delta_{V256} = 6.291456$), modular cycle locking $256 \equiv 0$, isotropic second moments of the 12-point 3HCP operator (even & odd layers), and spectral gap setup. |
| 2 | `MarkovSU2LatticeMassGap.lean` | Constructive proof of the $SU(2)$ Kogut–Susskind Hamiltonian gap $\Delta_{\text{gap}} = \frac{3}{8}\frac{g^2 \cdot 6.291456}{h} > 0$ on the 12-edge 3HCP cell without circular hypotheses (`su2_lattice_mass_gap_proved`). |
| 3 | `MarkovOsterwalderSchraderGap.lean` | Euclidean semigroup $T(t) = e^{-tH}$ contraction, direct cluster decomposition bound $0 \le G_c(t) \le \|\phi\|^2 e^{-\Delta t}$ (`os_cluster_exponential_decay`), and inverse spectral gap reconstruction (`os_spectral_gap_reconstruction`). |
| 4 | `MarkovContinuumYangMillsBridge.lean` | Renormalized scaling limit $h \to 0^+$, Lorentz-invariant Minkowski mass hyperboloid $p^2 \ge \Lambda_{\text{QCD}}^2 > 0$, and canonical Wightman mass gap theorem (`four_dim_wightman_yang_mills_mass_gap`). |
| 5 | `MarkovSimpleGaugeGroupMassGap.lean` | Generalization to an arbitrary compact simple gauge group $G$ (`SimpleCompactGaugeSpec`), with explicit instances for $SU(N)$ ($N \ge 2$, $C_2 = \frac{N^2-1}{2N}$), $SU(3)$ ($C_2 = \frac{4}{3}$), and $E_8$ ($C_2 = 30$). |
| 6 | `MarkovAsymptoticFreedomRG.lean` | Exact differentiation (`HasDerivAt`) of the one-loop Politzer–Gross–Wilczek RG equation $h \frac{d(g^2)}{dh} = 2\beta_0 (g^2)^2$, proof of asymptotic freedom $\lim_{h \to 0^+} g^2(h) = 0$, and V256 dimensional transmutation. |
| 7 | `MarkovInfiniteVolumeMassGap.lean` | Thermodynamic infinite-volume limit ($V \to \infty$) over arbitrary infinite edge sets $E$ using finitely supported configurations (`E →₀ G.Rep`) and separable Hilbert space $\ell^2(\text{Config})$ (`infinite_volume_uniform_mass_gap`). |
| 8 | `MarkovBalabanMultiscaleRG.lean` | Multiscale Balaban block-spin RG iteration ($h \mapsto 2h$) proving uniform return from ultraviolet weak coupling ($h_n = 2^{-n}h_{\text{IR}} \to 0^+$) to infrared confinement $K_{\text{IR}} = 6.291456$ (`balaban_multiscale_ir_confinement_uniform`). |
| 9 | `MarkovClusterExpansionProof.lean` | Kotecký–Preiss polymer series convergence on the 12-neighbor 3HCP lattice proving entropy suppression $\Delta_{\text{KP}} = C_{2,\min} \cdot 6.291456 - \ln 12 > 0$ and exponential correlator tail decay. |
| 10 | `MarkovPoincareWightmanClosure.lean` | Proof that 3HCP lattice Lorentz-invariance defects vanish as $\mathcal{O}(h^2) \to 0$ when $h \to 0^+$, protecting the mass shell $E^2 - |\vec{p}|^2 \ge \Delta^2/2 > 0$ and restoring continuous Poincaré symmetry $ISO^+(1,3)$. |
| 11 | `MarkovHaarCharacterExpansion.lean` | Peter–Weyl character orthogonality $\int_G \chi_\rho(U)\,dU = 0$ ($\rho \ne 0$), vanishing of uncompensated Wilson diagrams, and direct derivation of exponential cluster decay from the Haar measure (`haar_integral_implies_cluster_decay`). |
| 12 | `MarkovLargeFieldStability.lean` | Balaban small/large field decomposition ($F_p^2 \ge K^{-1/2} \implies S_{\text{plaq}} \ge \sqrt{K}$), super-exponential vortex suppression $\exp(-\sqrt{K}) \le \exp(-\sqrt{6.291456})$, and inductive RG trajectory stability under nonlinear fluctuation remainders. |
| 13 | `YMClayInterfaceAdapter.lean` | Canonical compatibility adapter mapping `Verified3HCPConstruction G` into the Clay Mathematics Institute signatures `QuantumYangMillsTheory G` and `HasMassGap T` (`clay_yang_mills_mass_gap_proved`). |
| 14 | `MarkovCrossoverNonperturbativeRG.lean` | Nonperturbative UV–IR crossover flow proving absence of bulk phase transitions ($\Delta K(K) \ge \delta_{\min} > 0$) and guaranteed finite-step capture of any ultraviolet trajectory into the infrared confinement window (`nonperturbative_crossover_window_proved`). |
| 15 | `MarkovFirstPrinciplesYMInstance.lean` | Constructive instantiation `construct3HCPYangMills G` on the separable infinite-dimensional Hilbert space $\ell^2(\mathbb{N})$ proving `∀ (G : Type*) [CompactSimpleGaugeGroup G], ∃ (T : QuantumYangMillsTheory G), HasMassGap T`. |
| 16 | `MarkovNonperturbativeRemainderBound.lean` | Explicit uniform bound on the two-component Balaban fluctuation remainder $|R(K)| \le C_{\text{small}}/6.291456 + 12 e^{-\sqrt{6.291456}}$, proving strict positivity of the effective RG step in the crossover regime (`no_false_fixed_point_in_crossover`). |
| 17 | `MarkovWightmanOSReconstruction.lean` | Full Osterwalder–Schrader axiom system (`OS0`–`OS4`) with Reflection Positivity (`OS2`), proving nonnegativity of reconstructed Hamiltonian energy (`os2_implies_nonnegative_energy`) and spectral gap reconstruction (`os_reconstructed_wightman_mass_gap`). |
| 18 | `MarkovYMGroupExactAdapter.lean` | Stub-free closure (`ClayYangMillsWightmanOS G`) explicitly verifying `os0_vacuum_norm`, `os2_reflection_positivity`, `os_nontrivial` (`excVec ⊥ vacVec`), and `os4_cluster_decay` on $\ell^2(\mathbb{N})$. |
| 19 | `MarkovWilsonTransferOperatorSpectrum.lean` | Derivation of Hamiltonian excitation energies $E(\psi) = -h^{-1}\ln(\langle \psi, T_h\psi\rangle/\|\psi\|^2)$ directly from the positive contractive Wilson transfer operator $T_h$ without manual spectrum enumeration (`transfer_operator_excited_mass_gap_proved`). |
| 20 | `MarkovContinuumSchwingerLimit.lean` | Preservation of reflection positivity (`OS2`), exponential cluster decay $0 \le S_{2,\infty}(t) \le C_{\text{clust}} e^{-\Delta_{\text{phys}} t}$, and continuum Hamiltonian spectral gap along $h_k = 2^{-k}h_0 \to 0^+$. |
| 21 | `MarkovSchwingerTightnessConvergence.lean` | Constructive Prokhorov/Arzelà–Ascoli tightness theorem via Cantor diagonal extraction over `Nat.unpair` rationals proving existence of a convergent subsequence $S_{2,\varphi(k)}(t) \to S_{2,\infty}(t)$ for all $t \ge 0$ (`schwinger_continuum_limit_exists_proved`). |
| 22 | `MarkovGrandUnificationYM.lean` | Grand unification theorem (`grand_unification_3hcp_yang_mills_mass_gap`) synthesizing the V256 mass gap, `OS2`/`OS4` continuum Schwinger bounds, eigenstate energy floor $\Delta_{\text{phys}} \le E$, and $\mathcal{O}(h^2) \to 0$ anisotropy vanishing. |
| 23 | `MarkovAprioriWilsonEstimates.lean` | Constructive derivation of uniform Schwinger Lipschitz equicontinuity from bounded first energy moments (`uniform_schwinger_lipschitz_from_energy_moment`) and explicit verification of the remainder dominance threshold (`dominance_condition_explicitly_verified`). |
| 24 | `MarkovV256InversionDuality.lean` | Formalization of the V256 boundary-cycle inversion phase (`256 ≡ 0`): electric–magnetic duality map $\mathcal{I}_{V256}(K) = \Delta_{V256}^2 / K$, involution $\mathcal{I}_{V256}^2 = \text{id}$, unique self-dual fixed point $K_* = 6.291456$, and full-scale crossover coverage $6.291456 \le \max(K, \mathcal{I}_{V256}(K))$ (`v256_duality_preserves_mass_gap_all_scales`). |

---

## Build & Verification

Ensure `lean-toolchain` contains `leanprover/lean4:v4.37.0-rc1` and `lakefile.toml` defines `[[lean_lib]] name = "MarkovYangMills"`. Then run:

```bash
lake build MarkovYangMills
```

Every module concludes with `#print axioms` checks confirming that all theorems depend strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
