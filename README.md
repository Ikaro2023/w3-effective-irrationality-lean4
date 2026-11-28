# An Effective Irrationality Measure for $W_3 = 2^{-4/3} B(1/3, 1/3)$

**Author:** Robert Kadlec (Masaryk University, Brno, Czech Republic; `kadlecr@mail.muni.cz`; ORCID `0009-0003-9245-8130`)  
**AI Provenance:** Purely AI-generated research directed and supervised by the author, who assumes full scholarly responsibility for all reported results.

## Main Result
We prove the effective irrationality measure $\mu_{\mathrm{eff}}(W_3) \le 4.9225204$ for the equianharmonic CM period quotient $W_3 = 2^{-4/3} B(1/3, 1/3) = \frac{3^{1/2}}{2\pi} \Gamma(1/3)^3 / 2^{4/3}$, together with an explicit all-$q \ge 1$ Apéry baseline for $\zeta(3)$. All 51 theorems across three Lean 4.33.1 modules (`lean/W3EffectiveCore.lean`, `lean/W3PadicFrobenius.lean`, `lean/W3EffectiveTransfer.lean`) pass five-checker verification (`lean`, `leanchecker`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) with zero `sorry`, zero `native_decide`, zero warnings, and standard axioms only.

## Files
- `paper/main.pdf`, `paper/main.tex` — Manuscript (CC BY 4.0)
- `lean/*.lean` — Three Lean 4.33.1 / Mathlib modules (`51` targets, Apache-2.0)
- `receipts/` — Five-checker verification JSON receipts
- `verify_w3.py`, `verify_p1_lean5_fixed.py` — Portable verification scripts (Apache-2.0)
- `SHA256SUMS.txt` — Complete SHA-256 manifest


## Permanent Zenodo Archive

- **Zenodo Record (v1.0.0):** [https://zenodo.org/records/24637875](https://zenodo.org/records/24637875) (Version DOI: `10.5281/zenodo.24637875`)
- **Concept DOI (All versions):** `https://doi.org/10.5281/zenodo.24637874`
