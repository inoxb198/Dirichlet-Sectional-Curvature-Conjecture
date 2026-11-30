# v20 small-coordinate scalar leaf data

`small_a_scaled_leaves.tsv` and `small_b4_component_leaves.tsv` are exact rational **input data**, not proof terms.

- Small-a has 10,567 leaf rows for the three cover trees (10,533 + 33 + 1). The `formal_schema_margin` is recomputed exactly as
  `delta_ratio_lower^2 - phi_ratio_upper*f_upper*max(gap_ratio_upper, 0)`.
- Small-b has 29 leaf rows for two cover trees (11 + 18). The `schema_margin` is recomputed exactly as
  `p_lower^2*q_lower + p_lower*v_lower + p_lower*b_lower*q_lower*l_lower + square_lower + correction_lower`.
- The P=2 audit scripts match the number of Euler–Maclaurin correction terms in the current Lean endpoint definitions. Higher-order audit scripts are retained as independent checks.

To validate table row counts, region counts, exact margin formulas, and strict positivity:

```bash
python certificates/audit_scripts/audit_v20_contract.py
python certificates/audit_scripts/audit_v20_summary.py
```

These checks use Python `Fraction` exact arithmetic. They do **not** prove the pointwise analytic enclosures required by `SmallAScaledScalarLeaf` and `SmallB4ScalarLeaf`; those analytic fields must still be proved in Lean before the rows can instantiate the global assembly theorem.
