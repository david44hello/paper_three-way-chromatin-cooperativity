# Kernel axiom audit

Lean reported dependencies for 43 distinct declarations in 43 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ChromatinGCI.chiSq_quantile_existsUnique` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.discussion_selection_example` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.remark1_V_trivial` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.remark1_mutual_ac_relint` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_1_unique_twin` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_2_pythagoras` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_2_unique_minimizer` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_gaussian_correlation` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_partition` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_triplet` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_2_scale_mixture` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_boundary` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_rho_eq_corr` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_rho_mem_Icc` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_scalar_blocks` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_4_tether` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_perp_iff` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_realizable_iff` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_three_loci` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_2_half` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_2_psi_triangle` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_concave` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_jensen` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_kernel` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_complete_case` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_star` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_wedge` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_2_regular` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_2_sticky` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_mixture` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_packing` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_strict_cube` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_strict_dim13` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_2_kl` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3a_loewner` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3b_dim` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3b_response` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_coop_iff_crossProduct` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_coop_iff_oddsRatio` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_log` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_scan_threshold` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_single_threshold` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_weights` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
