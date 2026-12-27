# Oil export sanctions and sovereign default

Jaewoo Lee · Research note and Lean 4 proofs · 27 December 2026 · v0.1.0

[Mathematical note](Proof.md) · [Main theorem](QR02Main.lean) · [Selected results](checks/results.tsv) · [Axiom audit](QR02Audit.lean)

An oil importer also holds the exporter's debt. It sets an export cap, taking into account its own oil surplus, the value of repayment and the damage it associates with resources left to the exporter. As the weight on damage increases, can the preferred policy switch repeatedly between inducing repayment and inducing default?

**Yes, even if every weight has an optimal policy.** In one competitive market the exporter defaults at every sufficiently large even integer weight and repays at every sufficiently large odd integer weight. All optimal policies at each of those weights induce the same decision. In a more structured market with domestic oil use, there can be at most three switches. Both conclusions follow from the assumptions specified below.

## What changes in the experiment

This is a two-date model with fixed debt. The importer chooses an optimal cap again at each nonnegative weight. The experiment varies the importer's valuation of damage, without imposing a path for the cap. The model leaves out new borrowing and rollover.

The debtor chooses repayment **R** or default **D** subject to a current consumption floor. The optimistic rule **O** lets the importer choose between tied best replies. Under **T** the debtor always repays at indifference. Neither rule breaks ties between the importer's optimal policies.

A switch counts only when all optima at one weight have one label and all optima at a higher weight have the opposite label. A tie between repayment and default, or a failure of attainment, contributes no label. A switch need not imply a unique cap. See [the original choice problem](QR01World.lean), [repayment priority](QR02World.lean), [the definition of a change](QR01Bound.lean) and [exact counts](QR02Spec.lean).

## Results and limits

| Question | Result | Lean entry points |
|---|---|---|
| Can switches continue without bound? | For every positive tolerance there is a single regular primitive economy with strict default under free trade and a higher immediate cost of default than of repayment. Free-trade net oil revenue exceeds this cost gap by at most the tolerance. In this economy the two rules have identical nonempty optimizer sets at every weight and arbitrarily long alternating sequences. | [unbounded_total](QR02Main.lean), [endless_all_eta and endless_sharp](QR02Endless.lean) |
| Can the importer lack a maximizing policy under T? | With nondecreasing, left-continuous damage, the set of such weights is empty or an interval. With arbitrary nondecreasing damage the sharp bound is countably many connected components. | [shapes_left](QR02IslandsLeft.lean), [components_countable and countably_infinite](QR02IslandsSharp.lean) |
| How much can domestic market structure restrict switches? | With the specified linear demand, quadratic costs and transfers after trade, either rule allows at most three switches. An example attains three under both. If damage equals remaining resources, T allows at most two, also attained. | [all_shares_three and physical_sharp](QR02Comprehensive.lean), [all_shares_linear_two](QR02Partial.lean), [linear_exactT](QR02OilPriority.lean) |
| Can repayment priority introduce a switch? | In a fixed example, O gives zero switches and T gives one. Both yield optima for every weight. The note gives the exact exceptional equalities for a default-to-repayment reversal in the specified cutoff case. | [Gain.exact_gain and paths](QR02FixedExample.lean), [SCut.gain_simple_iff](QR02Rule.lean) |

In the last example the decisive weight is **3/16**. Below it, only default occurs. At the threshold both labels occur. Above it, O still allows both labels while T allows only repayment. This is how the number of observed switches can rise when the set of admissible replies shrinks.

The domestic model assumes demand parameters satisfying `0 < d < A < 4d`, an import share strictly between zero and one, and two independent public revenue shares in the closed unit interval. The upper bounds hold across those shares. Sharpness is over the family. No three-switch bound is claimed for arbitrary demand or technology. The examples do not estimate actual sanctions or military outcomes.

## How to reproduce

Use a clean copy of the **complete source tree** with Git and [elan](https://github.com/leanprover/elan). The toolchain is Lean 4.37.0. The [manifest](lake-manifest.json) pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and fixes the transitive dependencies. Initial package and cache downloads require internet access and several gigabytes of disk space.

From the directory containing `lakefile.toml`, run the following commands in order. Stop if a command fails. On Linux, `sha256sum -c SHA256SUMS.txt` can replace the first command.

```sh
shasum -a 256 -c SHA256SUMS.txt
lean --version
lake exe cache get
LEAN_NUM_THREADS=2 lake build QR02
lake env lean -j2 -DautoImplicit=false -DmaxHeartbeats=400000 QR02Audit.lean
```

The Lake target builds 105 project modules. The last one, [QR02Audit](QR02Audit.lean), traverses the declarations of the other 104, including generated names. It rejects project axioms and any dependency beyond `propext`, `Classical.choice` and `Quot.sound`. The 1,351 entries in the public theorem index include generated equations and helper lemmas. They cannot be interpreted as a count of distinct research contributions.

The optional [Python driver](checks/verify.py) uses Python 3.9 or later and the standard library. It reruns the audit, compares its output with the name list and 112 references in 28 groups, and runs five exact-arithmetic checks. The additional replay mode applies LeanChecker to each module and can take several minutes. Choose one command according to the desired scope.

```sh
python3 -B checks/verify.py --examples-only
python3 -B checks/verify.py
python3 -B checks/verify.py --replay
```

The first command runs only the finite examples and needs no Lean installation. The other two require the successful build above. The proof sources establish the quantified results.

## Background and contributions

The trade-sanctions discussion in Bianchi and Sosa-Padilla, [*On wars, sanctions, and sovereign default*](https://doi.org/10.1016/j.jmoneco.2023.10.011), motivates the question. The authors already use repayment at indifference. The export-cap switching question here is a separate model specification. The [note](Proof.md) also distinguishes fiscal receipts from producer surplus and domestic welfare.

Jaewoo Lee directed the project and selected the research objectives. Claude developed the initial analysis and Lean proofs. GPT reviewed and extended the analysis, produced the additional proofs and checks, and prepared the release text. The formal checks concern the Lean statements as written. They do not establish empirical validity, priority or peer review.
