# Breaking the $1/d^3$ and $1/d^2$ Barriers for 2-Local Qudit Hamiltonians via Isserlis–SWAP Born-Squared Gaussian Rounding

**Author:** Lluís Eriksson (`editor@airr.science`)  
**License:** MIT  

## Overview

This repository contains the manuscript, AST-audited zero-float exact-$\mathbb{Q}$ certifier (`C00`–`C09`), independent Monte Carlo & adversarial `pytest` suite, figure generator, and standalone `Init`-only Lean 4.36.0 formalization for:

> **Breaking the $1/d^3$ and $1/d^2$ Barriers for 2-Local Qudit Hamiltonians via Isserlis–SWAP Born-Squared Gaussian Rounding**

### Main Results

1. **Theorem 1.1 (Qudit EPR and Gauge-Flat Bell Hamiltonians, all $d \ge 3$):**
   For $H = \sum_{e=(i,j)\in E} w_e |\Phi_{U_e}\rangle\langle\Phi_{U_e}|$ with $U_e = e^{i\phi_e} V_i V_j^\top$ (including the qudit EPR model $U_e = I_d$ on every weighted graph $G$ and arbitrary $U_e \in U(d)$ on every forest), elementary signed-permutation $B_d$-twirling + the Isserlis–SWAP quadratic floor + constant-denominator soft-clipped Born-squared Gaussian rounding on $\mathrm{SDP}_{\mathrm{Gram}}$ mixed with Edmonds–Blossom matching yields:
   - $\alpha_{\mathrm{EPR}}(d) > \frac{1}{d} + \frac{1}{8 d^2}$ for every $d \ge 3$,
   - $\alpha_{\mathrm{EPR}}(d) > \frac{1}{d} + \frac{1}{4 d^2}$ for every $d \ge 6$,
   - $\alpha_{\mathrm{EPR}}(d) > \frac{1}{d} + \frac{1}{2 d^2}$ for every $d \ge 16$,
   - $\alpha_{\mathrm{EPR}}(d) \ge \frac{1}{d} + \frac{4}{5 d^2} - O\!\left(\frac{\sqrt{\ln d}}{d^3}\right)$ as $d \to \infty$,
   - Certified benchmarks: $\alpha_{\mathrm{EPR}}(3) > 0.350509$ ($+5.15\%$ above $1/3$), $\alpha_{\mathrm{EPR}}(4) > 0.261787$, $\alpha_{\mathrm{EPR}}(5) > 0.210932$, $\alpha_{\mathrm{EPR}}(100) > 0.010073$.

2. **Theorem 1.2 (General Positive-Term $2$-Local Qudit Hamiltonians with Arbitrary $1$-Local Fields, Zero Symmetry):**
   For $H = \sum_{e\in E} w_e P_e + \sum_{i\in V} h_i$ ($P_e \succeq 0$, $h_i \succeq 0$, arbitrary Schmidt spectra and ranks), a single pure product-state algorithm on the $2$-qudit locally consistent SDP achieves the first non-vanishing constant-factor improvement above $1/d^2$ across all $d \ge 3$:
   - $\alpha_{\mathrm{gen}}(d) > \frac{11}{10\, d^2}$ for every $d \ge 3$ (and all $d \ge 2$ together with Parekh–Thompson 2022),
   - $\alpha_{\mathrm{gen}}(d) > \frac{5}{4\, d^2}$ for every $d \ge 30$,
   - $\alpha_{\mathrm{gen}}(d) \ge \frac{37}{21\, d^2} - O\!\left(\frac{\sqrt{\ln d}}{d^{5/2}}\right)$ ($\frac{37}{21} \approx 1.7619$).

3. **Theorem 1.3 (Degree-2 SDP Sharpness & Partial-Transpose Separation):**
   For every even $d \ge 2$ and standard symplectic $J \in O(d)$ ($J^\top = -J$, $J^2 = -I_d$), the orthogonal degree-$2$ SDP correlation block $M_J^{\mathrm{SDP}} = O_J O_{I_d} \in O(D)$ (corresponding to the partial transpose $(|\Phi_J\rangle\langle\Phi_J|)^{\top_2}$) achieves exact quadratic residue $-\frac{d^2-4}{(d-1)(d^2-1)} = -\frac{1}{d} - \frac{1}{d^2} + O(d^{-3})$, matching our universal Isserlis–SWAP floor $-\frac{d+2}{d^2-1}$ to leading order $-1/d$, whereas the physical symplectic singlet $|\Phi_J\rangle\langle\Phi_J|$ ($M = O_J$) attains $-\frac{d^2-4}{(d^2-1)^2} = -\Theta(1/d^2)$.

## Verification & Reproduction

```bash
# 1. Run AST-audited zero-float exact-Q certifier (C00-C09)
python3 src/verify_zero_float.py

# 2. Run independent Monte Carlo & adversarial pytest suite (11/11 checks)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 pytest -v -W error tests/test_adversarial.py

# 3. Verify standalone Init-only Lean 4.36.0 formalization (0 sorryAx, 0 native_decide, 0 Classical.choice)
lean -DwarningAsError=true lean/QuditD2Breakthrough.lean
```

## Repository Structure

- `src/verify_zero_float.py` — AST-audited zero-float exact-$\mathbb{Q}$ certifier (`C00`–`C09`)
- `src/independent_check.py` — Independent Monte Carlo & PSD verification suite
- `src/generate_figures.py` — Vector PDF figure generator (`paper/fig1..3.pdf`)
- `tests/test_adversarial.py` — 11 adversarial `pytest` checks
- `lean/QuditD2Breakthrough.lean` — Standalone `Init`-only Lean 4.36.0 formalization
- `certificates/cert_report.json` — Exact-$\mathbb{Q}$ JSON certificate output
- `paper/paper.tex` & `paper/paper.pdf` — A4 manuscript
