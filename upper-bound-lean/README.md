# `upper-bound-lean`

Lean 4.36.0 project proving `MartonPFR18a.marton_covering_18a` (`C_18 <= 496771739 / 100000000`)
and `MartonPFR18a.marton_covering_rounded` (`C_18 <= 124193 / 25000`).

## Layout

- `Challenge.lean`: isolated theorem statements (zero local imports, two Comparator `sorry` placeholders).
- `Solution.lean`: proves both target theorems with zero `sorry`.
- `MartonPFR/`: core entropy/PFR library (`[U2026]`), pure-`Nat` kernel checking layer (`[Hou2026-18a]`),
  retained inner cyclic identities (`CertInner/`, `[Iqb2026w]` & `[Hou2026-18a]`), and 55-step outer
  KL descent chain (`CertKL/`).
- `ATTRIBUTION.md`: pinned upstream commits, URLs, and MIT notices.
- `formalization.yaml`, `comparator.json`, `lakefile.toml`: Palomar metadata and build config.

## Build

```bash
lake exe cache get
lake --wfail build MartonPFR Solution
```

## License

Copyright (c) 2026 G. Du. Released under the MIT License (`../LICENSE`); see `ATTRIBUTION.md`.
