# Status of the formalization

**Open barriers: 0 of 12 compared theorems. Results assumed from the literature: 0.**

Every theorem listed in `comparator.json` is proved in the library `SharpLawExactWorthNodeDecision` with 0 `sorry`, 0
`native_decide` and only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean` states the 12
theorems with 12 intentional `sorry` placeholders.

The last module in each row contains the compared theorem. The others contain the main steps of its proof.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `sharp_exchange_law` | proved | `Main` |
| 2 | `upper_bound` | proved | `Evolution`, `Density`, `Potential`, `Energy`, `Gain`, `Star`, `FinalBound`, `Labels`, `Upper` |
| 3 | `lower_bound` | proved | `Plays`, `Sweeps`, `RoundCost`, `Parameters`, `Rounds`, `Lower` |
| 4 | `exchange_rate_limit` | proved | `Upper`, `Lower`, `Limits` |
| 5 | `fair_sign_limit` | proved | `Limits` |
| 6 | `near_optimal_uniform` | proved | `Upper`, `UniformLaw`, `Uniform` |
| 7 | `rare_ones_bounds` | proved | `Plays`, `Labels`, `RareOnes` |
| 8 | `rare_ones_limit` | proved | `RareOnes` |
| 9 | `arbitrary_weights_bound` | proved | `Upper`, `Weights` |
| 10 | `arbitrary_weights_constant` | proved | `Limits`, `Weights` |
| 11 | `path_ends_at_sink` | proved | `Paths` |
| 12 | `optimum_attained` | proved | `Optimum` |

Every part of the informal statement is covered: Theorem 1 with both bounds and both limits, Theorem 2, Theorem 3 with
its bounds and its limit, Corollary 4 with the remark on its constant, and the two facts that the setting asserts.

## Earlier work

No compared proof assumes a result from the literature. The following works are antecedents, not premises.

- Mike Paterson, Yuval Peres, Mikkel Thorup, Peter Winkler and Uri Zwick, *Maximum Overhang*,
  [doi:10.4169/000298909X474855](https://doi.org/10.4169/000298909X474855). Their spread inequality, Lemma 4.4, gives a
  bound for every S in a remark of the companion paper. That remark has a written proof and is not a compared theorem.
- Mark Braverman, Sumegha Garg and Or Zamir, *Tight Space Complexity of the Coin Problem*,
  [ECCC version](https://eccc.weizmann.ac.il/report/2021/083). Their game of splitting and merging masses, Theorem 5.2 and
  Lemma 5.16, is an earlier use of moves of mass for ordered read-once programs with two final states. The proofs here use
  another functional and do not use their theorem.
- Mark Braverman, Sumegha Garg and David P. Woodruff, *The Coin Problem with Applications to Data Streams*,
  [doi:10.1109/FOCS46700.2020.00038](https://doi.org/10.1109/FOCS46700.2020.00038). Theorem 13 bounds the same
  objective, the explained variance of the number of ones, for algorithms that read fair bits in order. Its resource is
  the information that the memory states hold, added up over the steps, and not a number of test nodes. Its constants
  are unspecified. No proof here uses it.
- Lin Tao, *Transition Score Leakage in Finite-State Binary Testing*,
  [hexagon:2612.04629](https://hexagonmath.org/abs/2612.04629v1). The proof of Lemma 7.1 counts splits of mass on an
  acyclic graph and bounds the second moment after L splits by (√2 L)^(2/3), without a sharp constant for explained
  variance. No proof here uses it.

`README.md` and `formalization.yaml` list the other related works.
