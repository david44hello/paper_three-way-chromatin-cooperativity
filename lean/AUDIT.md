# Kernel axiom audit

Lean reported dependencies for 66 distinct declarations in 66 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ChromatinGCI.chiSq_density` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.chiSq_quantile_existsUnique` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.chiSq_quantile_function` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.discussion_selection_example` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.remark1_V_trivial` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.remark1_boundary_example` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.remark1_mutual_ac_relint` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_1_unique_twin` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_2_pythagoras` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm1_2_unique_minimizer` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_gaussian_correlation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_partition` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_1_triplet` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_2_scale_mixture` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_clique_boundary` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_clique_integral` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_derivative` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_derivative_one` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_even_increasing` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_manifold` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_monotone` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_scalar_blocks` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_skew_block` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_wedge_boundary` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_3_wedge_integral` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm2_4_tether` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_perp_iff` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_rank` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_realizable_iff` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_1_three_loci` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_2_half` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_2_half_value` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_2_psi_triangle` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_concave` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_jensen` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_kernel` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_negative_eigenvalue` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_plugin_jensen` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm3_3_rates` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_complete_case` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_star` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_1_wedge` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_2_ensemble` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm4_2_ligation` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_kissing_number` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_mixture` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_packing` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_strict_cube` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_1_strict_dim13` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_2_kl` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3a_loewner` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3b_dim` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm5_3b_response` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_benjamini_yekutieli` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_bootstrap` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_coop_iff_crossProduct` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_coop_iff_oddsRatio` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_estimators_defined` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_fisher` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_likelihood_ratio` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_limit_laws` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_1_scan` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_lower` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_scan` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_single` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChromatinGCI.thm6_2_upper` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
