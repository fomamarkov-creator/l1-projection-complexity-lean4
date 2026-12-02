# Formal Verification of 3HCP-Lattice Yang–Mills Spectral Mass Gap, Osterwalder–Schrader Reconstruction, and Asymptotic Freedom in Lean 4

* **Author:** E. S. Markov (Evgeny S. Markov)
* **ORCID:** [0009-0005-2235-5464](https://orcid.org)
* **Location:** Astrakhan, Russia
* **Date:** December 2, 2026
* **Toolchain:** Lean `v4.37.0-rc1` / `Mathlib`
* **Verification Status:** `0 sorry`, `0 custom axioms` (verified strictly against `[propext, Classical.choice, Quot.sound]`)

---

## Overview

This directory contains a 7-module formalization in **Lean 4** establishing a rigorous, machine-verified mathematical bridge from the discrete 12-neighbor hexagonal close-packed spatial matrix (**3HCP**, invariant register $\Lambda_{\text{limit}} = 256$, pitch $\zeta = 1.024$, leeway $Le_0 = 0.024$, minimal lattice resistance quantum $\Delta_{V256} = 6.291456$) to non-Abelian lattice gauge theory, Osterwalder–Schrader cluster decomposition, one-loop renormalization group asymptotic freedom, and the infinite-volume thermodynamic limit.

---

## Module Architecture (7 Verified Files)

| # | File | Core Formalized Results |
| :--- | :--- | :--- |
| 1 | `MarkovYangMillsSpectral.lean` | Foundational invariants of the V256 matrix ($\zeta = 1.024$, $Le_0 = 0.024$, $\Delta_{V256} = 6.291456$), modular locking $256 \equiv 0$, isotropic second moments of the 12-point 3HCP operator (even & odd layers), and spectral gap formulation. |
| 2 | `MarkovSU2LatticeMassGap.lean` | Constructive derivation of the $SU(2)$ Kogut–Susskind Hamiltonian gap $\Delta_{\text{gap}} = \frac{3}{8}\frac{g^2 \cdot 6.291456}{h} > 0$ on the 12-edge 3HCP cell without input assumptions (`su2_lattice_mass_gap_proved`). |
| 3 | `MarkovOsterwalderSchraderGap.lean` | Euclidean semigroup $T(t) = e^{-tH}$ contraction, direct cluster decomposition bound $0 \le G_c(t) \le \|\phi\|^2 e^{-\Delta t}$ (`os_cluster_exponential_decay`), and inverse spectral gap reconstruction (`os_spectral_gap_reconstruction`). |
| 4 | `MarkovContinuumYangMillsBridge.lean` | Renormalized scaling limit $h \to 0^+$, Lorentz-invariant Minkowski mass hyperboloid $p^2 \ge \Lambda_{\text{QCD}}^2 > 0$, and canonical Wightman spectral gap theorem (`four_dim_wightman_yang_mills_mass_gap`). |
| 5 | `MarkovSimpleGaugeGroupMassGap.lean` | Generalization to an arbitrary compact simple gauge group $G$ (`SimpleCompactGaugeSpec`), including explicit instances for $SU(N)$ ($N \ge 2$, $C_2 = \frac{N^2-1}{2N}$), $SU(3)$ ($C_2 = \frac{4}{3}$), and $E_8$ ($C_2 = 30$). |
| 6 | `MarkovAsymptoticFreedomRG.lean` | Exact differentiation (`HasDerivAt`) of the one-loop Politzer–Gross–Wilczek renormalization group equation $h \frac{d(g^2)}{dh} = 2\beta_0 (g^2)^2$, proof of asymptotic freedom $\lim_{h \to 0^+} g^2(h) = 0$, and V256 dimensional transmutation $\Lambda_{\text{QCD}} = h_0^{-1}\exp(-6.291456 / (2\beta_0))$. |
| 7 | `MarkovInfiniteVolumeMassGap.lean` | Thermodynamic infinite-volume limit ($V \to \infty$) over arbitrary infinite edge sets $E$ using finitely supported configurations (`E →₀ G.Rep`) and separable Hilbert space $\ell^2(\text{Config})$ (`infinite_volume_uniform_mass_gap`). |

---

## Build & Verification

Add the following library entries to your root `lakefile.toml`:

```toml
[[lean_lib]]
name = "MarkovYangMills"
srcDir = "MarkovYangMills"
```

Run the build and axiom audit from the repository root:

```bash
lake build MarkovYangMills
```

Every module includes explicit `#print axioms` checks at the end of the file confirming zero `sorryAx` and zero user-defined axioms.
