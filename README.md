# A Pair of Qubits or an AI Predictor? Lean formalization

Lean 4 and Mathlib proofs of every numbered result in the main text of

> H. Azari Soufiani, *A Pair of Qubits or an AI Predictor? When Predictive Intelligence Replaces or Complements
> Quantum Entanglement*, preprint (2026).

Alice and Bob play a cooperative game without talking. Alice also holds an AI predictor: a forecast of Bob's
answer, or of his input, drawn from a kernel. The paper asks when such a predictor replaces a shared entangled
state, when the two complement each other, and how to test a given game. `Challenge.lean` states the results,
with the definitions they need, and imports only Mathlib. `Solution.lean` proves the same statements, under the
same names, from the library `QubitsOrAIPredictor`. `comparator.json` pairs the two files for Lean's comparator.

The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no
`sorry` outside the Challenge.

## The results

All names are in the namespace `QubitsOrAIPredictor`.

| Paper | Claim | Lean theorem | Status |
|---|---|---|---|
| Theorem 3, value alone | In CHSH, every classical plan with a forecast right with probability `p` (`1/2 ≤ p ≤ 1`), with coins of any law, wins at most `(1 + p)/2`; the paper's plans reach it | `predictor_value_alone` | proved |
| Corollary 4, replace | For `1/2 ≤ p ≤ 1`, the predictor matches any shared state exactly when `p ≥ 1/√2`; Tsirelson's bound for any state; one Bell pair reaches it | `predictor_matches_entanglement_iff` | proved |
| Theorem 5, the max law | Forecast of Bob's answer plus any state: the best is `max{(2 + √2)/4, (1 + p)/2}`, reached by one Bell pair | `max_law` | proved |
| Theorem 6, complements | Forecast of Bob's private bit plus any state: the best is `(1 + √(p² + (1 − p)²))/2`, reached by one Bell pair, above both other values for `1/2 < p < 1` | `predictor_complements_entanglement` | proved |
| Theorem 7, what a predictor adds | Classical plans: `V_C ≤ V_P(K) ≤ δ V_C + (1 − δ) V_P(id)` | `predictor_gain_classical` | proved¹ |
| | With a state: `V_Q ≤ V_PQ(K) ≤ δ V_Q + (1 − δ) V_PQ(id)`, on each fixed state and over all finite-dimensional states | `predictor_gain_quantum` | proved |
| | `V_PQ(K) ≥ V_P(K)`; a perfect forecast of Bob's input leaves a state nothing to add | `predictor_gain_quantum_lower` | proved |
| Proposition 8, perfect action prediction fails | In the game `G_h`, a forecast of Bob's answer, even a perfect one, adds nothing: alone the value stays `3/4`; with a state the best value stays `(2 + √2)/4`, in the commuting-operator and tensor-product models, reached by one Bell pair that ignores the forecast. A perfect forecast of his input wins surely | `perfect_action_prediction_fails` | proved¹ |
| Theorem 9, the row-sum test | XOR games: a forecast of Bob's answer adds at most `(1 − δ) R_A/2`, classically, on each fixed state and over all finite-dimensional states; nothing when every row sum is zero | `row_sum_test` | proved¹ |
| Theorem 10, the exact test | CHSH with a flip-symmetric kernel of Bob's answer plus any state: the exact value, reached by one Bell pair, and when a Bell pair adds to the predictor | `exact_test` | proved¹ |

¹ The classical value in this result is a maximum over deterministic plans; that shared coins do not raise it is
proved here for CHSH (Theorem 3), not for every game. See Model and scope.

Definition 1 and Assumption 2 of the paper are the setting; they are the definitions of the Challenge.

## Model and scope

Quantum strategies are in the commuting-operator model:
- a state is a positive, normalized real-linear functional on any unital C⋆-algebra;
- measurements are finite POVMs; a two-outcome measurement is written as an operator `T` with `−1 ≤ T ≤ 1`;
- Alice's operators commute with Bob's.

This contains the tensor-product model. The following theorems also state that model on its own, with a density
matrix on a pair of finite-dimensional systems and local measurements (`a ⊗ I` for Alice, `I ⊗ b` for Bob):
`max_law`, `predictor_complements_entanglement`, `predictor_gain_quantum`, `predictor_gain_quantum_lower`,
`perfect_action_prediction_fails`, `row_sum_test` and `exact_test`. The values "over all finite-dimensional
states" in Theorems 7 and 9 are suprema in that model.

Shared coins of any law are a seed drawn from any probability space, and a winning probability with coins is an
integral over the seed. `predictor_value_alone`, `max_law`, `predictor_complements_entanglement` and `exact_test`
state their bounds with such coins.
The average over the seed is Lean's Bochner integral, which is `0` when the integrand is not integrable; so the
bounds need no measurability hypothesis, and they say something for every integrable strategy.

The classical values in Theorems 7 and 9, Proposition 8 and the first claim of Theorem 10 are maxima over
deterministic plans. That shared coins do not raise them is proved here only for CHSH (Theorem 3).

Three descriptions of a quantum strategy are used, each where the paper uses it: POVM strategies on a state
(Theorem 7), two-outcome observables in XOR games (Theorem 9), and direct bounds on the winning probability
(Corollary 4, Theorems 5, 6 and 10, Proposition 8). No theorem here links them. The measurements that reach
the values (Bob's two observables at a right angle in Theorem 6, Alice's threshold rule in Theorem 10) are
constructed in the proofs and not stated as separate theorems.

Bell-pair witnesses. Every "reached by one Bell pair" is proved on the state `(|00⟩ + |11⟩)/√2` of two qubits,
with Alice's measurements acting on her qubit only and Bob's on his (`bellω`, `OnAlice`, `OnBob` in the Challenge).

Not formalized: the paper's numerical values, figures, examples and case studies.

## Build and check

```
lake exe cache get
lake build
python3 check.py
```

`check.py` runs every check of this package and writes a log to `logs/`:
- the required files, the toolchain and the dependency pins;
- the module system and the size limits;
- the Challenge imports only Mathlib;
- `QubitsOrAIPredictor/Defs.lean` is the definitions block of `Challenge.lean`, byte for byte;
- no `sorry`, `axiom` or unsafe code outside the Challenge;
- `lake build`, with no warning beyond the Challenge's `sorry`s;
- `scripts/Compare.lean`: every definition and statement of the Challenge is identical in the Solution's
  environment, and every declaration of the library and the Solution uses only the standard axioms;
- Mathlib's environment linters over the library and the Solution;
- `lake comparator --paranoid` (Lean's comparator, with its additional independent kernels). It runs in a sandbox
  on Linux, which needs `bubblewrap` (`sudo apt-get install bubblewrap` on Ubuntu; on Ubuntu 24.04 also
  `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`, as in `.github/workflows/check.yml`); elsewhere
  `check.py` adds `--inadvisably-no-sandbox`.

`python3 check.py --quick` skips the last step. After a change to the definitions in `Challenge.lean`,
`python3 check.py --write-defs` rewrites `QubitsOrAIPredictor/Defs.lean`.

Lean `v4.35.0`, Mathlib `v4.35.0`.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | the statements and their definitions; Mathlib only |
| `Solution.lean` | the same statements, proved from the library |
| `QubitsOrAIPredictor/Defs.lean` | the Challenge's definitions, word for word |
| `QubitsOrAIPredictor/CHSHClassical.lean` | CHSH with classical plans: eight cells, at most six wins (Theorem 3) |
| `QubitsOrAIPredictor/OperatorBounds.lean` | states and two-outcome measurements; the tensor-product model |
| `QubitsOrAIPredictor/BellPair.lean` | two qubits, the Bell pair and its correlations |
| `QubitsOrAIPredictor/MaxLaw.lean` | the upper bound of Theorem 5 |
| `QubitsOrAIPredictor/Complement.lean` | the upper bound of Theorem 6; Tsirelson's bound (Corollary 4) |
| `QubitsOrAIPredictor/Coins.lean` | shared coins of any law (Theorems 3, 5 and 6) |
| `QubitsOrAIPredictor/GameClassical.lean` | finite games, the common mass, classical plans (Theorem 7) |
| `QubitsOrAIPredictor/GameQuantum.lean` | quantum strategies in a finite game (Theorem 7) |
| `QubitsOrAIPredictor/GameValues.lean` | the quantum values and their bounds (Theorem 7) |
| `QubitsOrAIPredictor/GameGh.lean` | the game `G_h` (Proposition 8) |
| `QubitsOrAIPredictor/XorClassical.lean` | XOR games and kernels of a binary target, classical plans (Theorem 9) |
| `QubitsOrAIPredictor/XorState.lean` | XOR games on a state (Theorem 9) |
| `QubitsOrAIPredictor/ExactTest.lean` | the exact test (Theorem 10) |
| `QubitsOrAIPredictor/Witness.lean` | the Bell-pair witnesses with local measurements |
| `scripts/Compare.lean` | the direct comparison of the Challenge and the Solution |
| `check.py` | every check, one command |

## License and citation

MIT (`LICENSE`). Please cite the paper (`CITATION.cff`). Use of AI tools is described in `formalization.yaml`.

## Sources

The results that others proved first, and the tools the proofs rely on:
- J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, "Proposed Experiment to Test Local Hidden-Variable
  Theories", Phys. Rev. Lett. 23, 880 (1969): the CHSH game.
- B. S. Cirel'son (Tsirelson), "Quantum generalizations of Bell's inequality", Lett. Math. Phys. 4, 93 (1980):
  the bound `(2 + √2)/4` and the measurements that reach it.
- R. Cleve, P. Høyer, B. Toner and J. Watrous, "Consequences and Limits of Nonlocal Strategies", CCC 2004: XOR
  games.
- M. Pawłowski, J. Kofler, T. Paterek, M. Seevinck and Č. Brukner, "Non-local setting and outcome information
  for violation of Bell's inequality", New J. Phys. 12, 083051 (2010), and G. Pütz, D. Rosset, T. J. Barnea,
  Y.-C. Liang and N. Gisin, "Arbitrarily Small Amount of Measurement Independence Is Sufficient to Manifest
  Quantum Nonlocality", Phys. Rev. Lett. 113, 190402 (2014): the value `(1 + p)/2` of Theorem 3.
- T. Lawson, N. Linden and S. Popescu, "Biased nonlocal quantum games", arXiv:1011.6245 (2010): the value of
  Theorem 6, given the forecast.
- D. Baruah, S. Teli and A. A. Kulkarni, "Nonlocal Teams and Information Structures", arXiv:2606.08645 (2026):
  the value of Theorem 5 on a fixed Bell pair with qubit measurements.
- W. Doeblin, "Éléments d'une théorie générale des chaînes simples constantes de Markoff", Ann. Sci. École
  Norm. Sup. 57, 61 (1940): the common mass of a kernel.
- D. Blackwell, "Equivalent Comparisons of Experiments", Ann. Math. Statist. 24, 265 (1953): garbling.
- K. Löwner, "Über monotone Matrixfunktionen", Math. Z. 38, 177 (1934), and E. Heinz, "Beiträge zur
  Störungstheorie der Spektralzerlegung", Math. Ann. 123, 415 (1951): the operator monotonicity of the square
  root.

Mathlib lemmas are the Mathlib community's work.
