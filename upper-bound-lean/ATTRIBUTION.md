# Attribution and Upstream Provenance

This package is released under the MIT License (`../LICENSE`) and builds on the
following MIT-licensed upstream developments:

1. **Ali Uyar (2026), `[U2026]`:**
   - Source: `https://github.com/aliuyar1234/verified-math-bounds`
   - Pinned commit: `8dd05667fb41961e08e6562cc48aeb86dd6550fd` (`131-marton-pfr-exponent`)
   - License: MIT (`Copyright (c) 2026 Ali Uyar`)
   - Contribution: Core Lean 4 Shannon-entropy, Marton/PFR, witness, and covering library.

2. **Abdul Rahim Iqbal (2026), `[Iqb2026w]`:**
   - Source: `https://github.com/abdulrahimiqbal/verified-world-records/tree/fb71e95b47a51594e62729e0c6c56f0f63973913/examples/pfr_18a_ub_498229`
   - Prior bound: `4.982289831*` (starred entry in `teorth/optimizationproblems` `constants/18a.md`, 20 Dec 2026)
   - License: MIT (`Copyright (c) 2026 Abdul Rahim Iqbal`)
   - Contribution: Exact-rational diagram verification conventions and the 159 retained inner
     cyclic rational identities (`MartonPFR/CertInner/`).

3. **Anders Houlberg (2026), `[Hou2026-18a]`:**
   - ORCID: `0009-0001-5943-3957` (author attribution follows `teorth/optimizationproblems` `constants/18a.md` and the Palomar Registry entry)
   - Source: `https://github.com/joangorting/ainders-marton-pfr-18a-palomar/tree/1ce7856a63ea6acc79ea9768cf1a170930609ede`
   - Palomar entry: `https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000138&version=1` (`doi:10.5281/zenodo.25538970`, `aiXiv:2612.08538`, 22 Dec 2026)
   - Prior bound: `4.97893775` (unstarred verified bound in `teorth/optimizationproblems` `constants/18a.md`)
   - License: MIT (`Copyright (c) 2026 Anders Houlberg`)
   - Contribution: Lean 4.36.0 `module` port, pure-`Nat` kernel-checked certificate
     verification layer, and the pruned 159-identity `MartonPFR/CertInner/` proof closure.

4. **Newly Synthesized Components (G. Du, 2026):**
   - Outer KL descent chain (`MartonPFR/CertKL/`), exact-rational row table (`klTable`),
     and updated headline theorems in `Challenge.lean` and `Solution.lean`.

5. **Background:**
   - W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of Marton*,
     `arXiv:2311.05762`.
   - `teorth/optimizationproblems`, `constants/18a.md` (maintainers: Damek Davis, Paata Ivanisvili, Terence Tao).
