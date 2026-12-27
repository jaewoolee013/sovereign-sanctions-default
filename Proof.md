# Economic sanctions and sovereign default
## Repayment priority and domestic oil markets

Jaewoo Lee · 27 December 2026 · v0.1.0 · [Overview and reproduction instructions](README.md)

The results concern an independently specified two-date game. The discussion of trade sanctions in Bianchi and Sosa-Padilla, [*On wars, sanctions, and sovereign default*](https://doi.org/10.1016/j.jmoneco.2023.10.011) ([author manuscript](https://sosapadilla.github.io/files/papers/Working_papers/russian_default_web.pdf), §2.6), motivates the question. Their reserve restriction and the oil export quota here are different policy instruments. Their model already uses repayment at debtor indifference. For domestic and international oil trading under sanctions see also [Gars, Spiro and Wachtmeister](https://doi.org/10.1007/s11127-025-01302-4). A war loss is a penalty evaluated at the debtor's remaining fiscal resources. It does not measure observed military spending or success. All numerical examples are theoretical. The switching problem and assumptions below are specific to this note. The [README](README.md) explains AI contributions and the scope of verification.

### Principal results

* Priority removes an action from the debtor's indifference set. It need not remove ties between policies. For nondecreasing damage, failure of attainment can arise from a left discontinuity in damage or an excluded default at the repayment boundary. When damage is continuous, or even left-continuous, the failure set is at most one interval. For arbitrary nondecreasing damage the sharp bound on its number of connected components is countable infinity.
* With repayment a best response under free trade and default costlier at the initial date, priority allows at most one switch in the primitive oil market. Strictly increasing damage allows none. When current default costs more than repayment, default is strictly optimal at free trade, the claim is positive and free net revenue exceeds the cost gap, no finite universal bound exists over regular primitive markets. A single regular market gives infinitely many genuine alternations with exact optima at every weight. The example works with an arbitrarily small positive excess of free revenue.
* Under the competitive linear-demand and quadratic-cost domestic model below, the sharp upper bound is three for either rule, across all permitted public shares. All four refined cells are sharp with identical optimal policy sets across the two rules and attainment throughout. For identity damage, priority has a sharp bound of two. The individual-market test identifies exactly when priority can introduce a new D-to-R reversal, even if there is never a missing policy.

## 1. Primitives, actions and exact outcomes

Let $r=R$ mean repayment and $r=D$ default. Their current costs are $c_R=\kappa$ and $c_D=\phi _0$, and future costs are the promised payment $B$ and default loss $\phi _1$. Write $\delta =\phi _0-\kappa$. Bankruptcy costs, the principal and the floor are parameters of the debtor. At gross resources $m$, an action is feasible if $m-c_r$ meets the floor. Its value is $U(m-c_r)+\beta  V(y_1-\ell _r)$ with the indicated future cost $\ell _r$. The current utility is continuous, strictly increasing and strictly concave on the feasible ray, the future utility is strictly increasing, $\beta >0$, and default is feasible already at $m=y_0$. Best means feasible and at least as good as every feasible alternative. Under the optimistic rule O the sanctioner may select either best reply at a debtor tie. Under T use R whenever it is best and D otherwise. On the feasible export domain default is always affordable. At each attainable level of gross resources T therefore selects exactly one action.

The primitive oil economy specifies a benefit function for purchases, signed other demand strictly decreasing at positive prices, a continuous convex extraction cost $C$ vanishing at zero, and a capacity. At a cap $q\ge 0$, sales $x$ maximize $p x-C(x)$ at the given price on the interval from zero to the smaller of the cap and capacity. Home maximizes benefit less expenditure over nonnegative purchases. Demand clears the market. Regularity includes a free equilibrium $(p_f,X,z_f)$ with unique home purchases at that price, purchase attainment at each positive price and absorption of every quantity in $[0,X]$ at some positive price. The sanctioner receives $L=\alpha (\kappa +\beta _h B)\ge 0$ with both factors nonnegative. The coefficient $\eta \ge 0$ weights a nondecreasing damage function $G$. The stronger predicate World.Strict requires strict increase, continuity and positive claims. It is invoked only where stated.

Home chooses a cap first. A policy includes the resulting equilibrium and the debtor's reply. Oil profit is $\rho (x)=p(x)x-C(x)$, gross resources are $m=y_0+\rho (x)$, and home oil surplus is $S(x)$. The objective at each weight is the global maximum of

$$
S(x)+L\mathbf{1}_{\{r=R\}}-\eta G(y_0+\rho(x)-c_r).
$$

The repeated use of $B$ for benefit and principal in the source is resolved by the respective structures. The notation uses $d$ as shorthand for the cost difference $\delta$ in Sections 2–3. In Sections 5–7 it denotes a domestic demand parameter. Lin.Δ equals $-\delta$ while the Bent examples use the opposite convention. Booleans for debtor labels are true for R. Booleans for the policy rule in the new oil model are true for T.

### Reduction and choice quantifiers

The base model gives supply and demand monotonicity by adding the two optimization inequalities at two prices. Strict decrease of signed residual demand makes a clearing price unique for each attained quantity. Together with the free equilibrium, price-taking supply and the absorption assumption, the cap implements the smaller of $q$ and $X$. Restricted supply yields nonnegative profit by comparison with zero. All quantities in the compact interval are implementable by setting $q=x$. Price and optimized surplus are continuous there, price is nonincreasing and surplus nondecreasing. These results are reused as formal lemmas in QR01World, QR01Primitive and their dependencies. See [QR01World](QR01World.lean) and [QR01Primitive](QR01Primitive.lean) for the formal arguments. No concavity of $\rho$ follows from these hypotheses alone.

For T, replace the old admissibility condition by Best R on R and its negation on D. Given a physical policy, uniqueness of the price at its exports transfers both the best-response test and welfare to the reduced game. Conversely the implementing cap $q=x$ recovers any reduced action with the identical welfare at every weight. Comparison in each direction with **all** competing policies gives World.outT_iff, onlyT_iff, existsT_iff and changesT_iff. The new domestic economy has its own physical equivalence below.

Out means that at least one maximizer realizes the specified label. Only requires Out and absence of the other label. Both requires both labels and missing means neither. Changes $n,r$ requires $n+1$ strictly increasing nonnegative weights with Only labels alternating, starting at $r$. A longer sequence supplies shorter ones by restriction. Exactly $n$ also excludes $n+1$ from either initial label. For $n=0$ it still requires a sole label somewhere. A completely tied ray need not satisfy Exactly 0. The definition is deliberately silent about intervening weights. When exact optimizers exist throughout, this is stated separately.

No assumption is imposed that finitely many caps or weights suffice. At each weight the tests below use suprema with empty-branch guards or pointwise inequalities on compact graph closures. They require no oracle that first supplies an optimizer. For arbitrary unspecified real functions these are mathematical criteria, without a claim of finite algorithmic decidability.

## 2. Exact existence and the four states

The results below use QR01.World.Regular and QR01.World.PlayT, through QR02World. The value of a policy with quantity x and label r is F_r(x)=S(x)+L·1_{r=R}−ηH_r(x), where H_r=G(y₀+ρ−c_r). Throughout η≥0. Let R denote the quantities where repayment is a best response and D the remaining quantities of I=[0,x_f]. Thus D comprises strict defaults. The repayment set is compact, since default is affordable everywhere and the feasibility and utility inequalities for R are closed on its affordability domain. Debtor ties belong only to R. Policy ties are preserved.

### General branch test

Write A_r for the set of achieved scores in branch r and M_r for its supremum when nonempty. Every score is bounded above by S(x_f)+L·1_{r=R}−ηG(y₀−c_r). A label occurs among exact optimizers iff M_r is attained in that branch and each nonempty opposing branch has supremum at most M_r. This also covers discontinuous G and an empty branch. In Lean, TopT is defined using sSup, while the comparison with an empty opposing set is guarded and an empty branch never attains anything. See World.outT_top_iff. At η=0 compare the last R quantity, if any, with the free D quantity if free trade defaults. If the free quantity is R it wins weakly by S monotonicity and L≥0. No continuity of G is required. See World.existsT_zero.

### Continuous damage

If a branch is empty then the other is the full compact interval, with that label alone optimal. Otherwise R attains its maximum M_R and continuous D scores extend to the compact closure of D. Their maximum there equals M_D by continuity. Write A for attainment on D itself. Only R occurs iff M_D≤M_R and either M_D<M_R or A fails. It chooses only D iff M_R<M_D and A holds. Both labels occur iff M_R=M_D and A holds. No policy is optimal iff M_R<M_D and A fails. See Game.no_R_only_D_T, Game.no_D_only_R_T and World.fourT_iff.

There is a test without finding either payoff optimum. Define B=R∩closure(D). When both branches occur, for free default let b=max R, otherwise let b=max closure(D). These descriptions give b=max B. To see this, cover any terminal interval by the two closed sets R and closure(D). If its left endpoint lies in one set and the free quantity in the other, connectedness forces an overlap weakly to the right of that left endpoint. Apply this to the rightmost point of whichever closed set is being maximized. This gives the same b even with multiple components or a point of tangency. See Game.borderT_last and Game.borderT_iff_nonempty.

For d=φ₀−κ>0 each actual D has strictly higher resources than every R. Equality contradicts deterministic selection and the reverse order contradicts strict single crossing for the more costly decision D. At a missing boundary R remains affordable with slack, while D may be exactly at its floor. Both responses are weakly optimal by continuity of the utilities on their feasible domains. Thus all such boundary points share the same resources by single crossing. For d<0 the opposite inequality holds between D and R resources. By continuity of resources all D closure points then have no more resources than every R. Comparing two interface points in each direction proves equality there, even at a floor discontinuity. For d=0 the response is constant. See Game.et_same_res. Consequently S monotonicity gives F_D(x)≤F_D(b) at every missing boundary. A is true iff some actual D matches or beats F_D(b). If a strictly higher supremum occurs, the compact maximum cannot be missing. Equality at any actual D also suffices. See Game.reachesT_D_iff.

Write M for the nonnegative weights with no optimum. At weight η, failure means that d>0 and both branches exist and the following strict inequality holds for every actual pair (x,r).

    S(x)+L·1_{r=R}−S(b) < η(H_r(x)−H_D(b)).

Indeed a missing, strictly dominant supremum can only be at B, whose best shadow score is at b. Conversely no actual maximum can fall strictly short of a limit of actual scores. When d≤0, F_R(b)≥F_D(b), ruling out failure. This proves the test and an attainment guarantee when even one actual policy attains equality. See World.no_optT_iff and World.existsT_iff_border. When free trade defaults, every priority optimum is also a baseline optimum. For d>0 any deleted D tie, including an interval tie, has the same revenue as b and quantity at most b. Its D score cannot exceed the limiting score. For d≤0 the R score covers every deleted D. See Game.optT_to_opt_free_D.

M is an interval by the strict linear tests with b independent of η. Every point of M has a larger point of M. Indeed every actual D has weakly higher damage than the missing D, so all D inequalities persist as η increases. The R margin is uniformly positive by compactness and its rate of loss is bounded by H_D(b)−G(y₀−κ) when this number is positive. Thus M is empty, (a,u), [a,u), (a,∞), or [a,∞), with a≥0 and an included lower endpoint strictly positive. At b the test requires L<η(H_R(b)−H_D(b)). If M is nonempty, it is bounded above precisely when some R has strictly lower damage than H_D(b). Necessity follows by persistence of every inequality if no such R exists. Sufficiency follows from the upper bound on η from that one R. With strictly increasing G and ρ(0)=0, zero exports induce R whenever R is possible and d>0. The boundedness criterion is then ρ(b)>d. See World.missingT_shapes, Game.missingT_claim_bound, Game.missingT_bdd_iff and World.missingT_bdd_revenue.

### Sharp examples

The back and back3 gaps are exactly (3/5,9/7) and (1,∞). In back any missing boundary has revenue 15/4 and quantity at most 5/2. Comparison with R at quantities 3 and 0 forces both strict endpoint inequalities. In back3 any missing boundary has revenue 27 and quantity at most 3, and comparison with R at 0 forces η>1. The reverse inclusions use the open intervals proved in [BackThree](BackThree.lean) and the base model. See QR02.Examples.back_exact and back3_exact.

In the examples, Lin parameters follow the field order in [QR01Linear](QR01Linear.lean), namely the choke price, capacity, present default cost, present repayment cost less present default cost, resources after default at zero oil revenue, revenue at indifference, debt due next period, the current consumption floor and the fraction of claims held by the sanctioner.

For closed lower endpoints let G(w)=w|w| and α∈[0,1/16]. Use Lin(A,c,4,−3,1,rh,2,1/2,α), hence L=2α and v=x(A−x). The two triples (A,c,rh)=(8,2,7),(4,1,0) give b=1,0. They produce [1/96,(1−2α)/48) and [1/8,∞), respectively. For x>b the D damage difference divided by x−b is P(x)=(A−x−b)(2+v(x)+v(b)). Its excess over P(b) is (x−b)((A−x−b)²−2−2v(b)), positive throughout (b,c]. Hence all strict D tests hold iff 1≤ηP(b), by taking the right-hand limit. For b=1 comparison with R at x=0 forces η<(1−2α)/48. The inequality (4+v(x))²≥16+64x on [0,1] and 2α≤1/8 suffice for all other R. In detail, at η=1/96 the R margin is at least 1/2−2α−x/3>0. At η=(1−2α)/48 it is at least x(64(1−2α)/48−1)≥0. Interpolate strictly before that endpoint. For b=0 the sole R loses when η≥1/8. See boundFamily_exact and rayFamily_exact.

### Monotone damage with jumps

For each r close the set of realized pairs (x,H_r(x)) of that label. Its closure lies in a compact rectangle by bounded resources and monotonicity of G. The score S(x)+L·1_{r=R}−ηh is continuous on that rectangle. An optimizer fails to exist iff a point of either closure strictly dominates every actual score. Sufficiency follows by approximation and necessity by maximizing on the two compact closures. For a limit pair (x,h), let w=y₀+ρ(x)−c_r. Monotonicity gives G(v)≤h for v<w and h≤G(v) for v>w. If the limiting quantity is admitted for r and the limiting score strictly dominates, h<G(w) by direct comparison. Thus G jumps from the left. If the limiting quantity is excluded, it is a D boundary. For d<0 the actual repayment at x uses fewer resources than w so its damage is at most h, contradicting strict dominance. At d=0 there is no boundary. For d>0 every strict D has higher resources than this R, hence G(w)≤h, and h equals the right limit. See World.no_optT_plot, Game.plot_obstruction and Game.level_edge.

The monotone function G taking values 0,1,3,4 on w<8, 8≤w≤13, 13<w<16, and w≥16 gives M=(0,1/2)∪(1,∞) under Lin(8,3,1,1,2,0,2,1/2,1/3). Under T every quantity selects R, including a debtor tie at zero exports, L=1 and d<0. The limiting scores from below at x=1 and 3 are 3 and 5−3η. Actual candidates are x=2 with 4−η and x=3 with 5−4η. Their comparison gives the result, including η=0. See jump_reg, jump_exact and jump_not_cont. The separate QR02.MirrorCheck.counter concerns the weakening of the low-revenue test, discussed in Section 4.

### Damage with jumps. A sharp countability theorem and a one-sided continuity result

Use a regular primitive World and the priority rule T. Let M denote the nonnegative weights with no exact optimizer. A policy has a label r, an intercept Aᵣ(x) = S(x) + L·1{r=R} and a slope coefficient Hᵣ(x) = G(y₀+ρ(x)−cᵣ). Its value at η is Aᵣ(x)−ηHᵣ(x). In this section the term slope coefficient means the quantity subtracted per unit of η. Only G needs special treatment. The surplus of the sanctioning country is continuous by the primitive market theorem.

### Arbitrary nondecreasing G

For each label r, close the graph of (x,Hᵣ(x)) on the quantities admitted by T. At η a point of the closure is a witness if its value strictly exceeds every attainable policy value. The graph-closure test in QR02ExistJump proves that such a witness exists exactly on M. We refine this test.

Write w=y₀+ρ(x)−cᵣ, and take a witness (x,h). There are two possibilities.

1. The action at x is admitted. The graph theorem gives h<G(w) and G(v)≤h for every v<w. Put m=sup{G(v) | v<w}. Every realized graph point has second coordinate either ≤m or ≥G(w). That union of closed half-lines is closed, so h also belongs to it. Consequently h=m=G(w−). Continuity at w is impossible by taking the left limit.
2. A default action at x is excluded. The graph theorem gives κ<φ₀ and x in E=R∩closure(D), where D denotes strict defaults. It also gives h≤G(v) for v>w. Every actual default leaves a budget strictly higher than w by the ordering of resources across the two actions. Hence its damage is at least inf{G(v) | v>w}. The same lower bound holds throughout the default graph closure, proving h=G(w+). All x in E have the same resources. Thus this case contributes at most one slope coefficient.

The set V of all left limits at discontinuities, enlarged by the right limit at E if E is nonempty, is countable by monotonicity. For h in V let M(h) consist of all nonnegative η with a witness of slope coefficient h. If two weights have witnesses with the same h, whichever of these witnesses has the higher intercept strictly beats every actual policy at both weights. Its difference from any fixed actual score is affine in η, so the same strict comparison holds throughout the intervening interval. This works for an infinite policy set without any uniform lower bound on margins. Hence M(h) is order-connected and M is the union of these countably many intervals. The connected components of M are at most countable too. Each nonempty M(h) lies entirely inside one component, and each component meets at least one such interval. The empty, singleton, open, closed, and half-open cases require no special convention here.

Lean declarations are QR01.Game.level_left, level_edge, levels_countable, level_of_gap, interval_levelRegion, regions_cover, and QR01.World.countable_intervals and components_countable.

### Left-continuous G

Suppose G is continuous from the left at every point. Then h≥G(w) at every point of either graph closure by the left inequality of plot_squeeze. The first kind of failure is impossible. If κ<φ₀ and E is nonempty take its rightmost member b. Its resource level is shared by all of E. Write d⁺=G((y₀+ρ(b)−φ₀)+). The default graph closure contains (b,d⁺). Indeed, the projection of the compact graph closure is closed and contains D, hence contains b. Every point above b in that closure has height d⁺ by the right-limit argument. Monotonicity of S makes this the best missing default line among points of E.

It follows that η belongs to M exactly when κ<φ₀, the boundary b exists, and

    Aᵣ(x) − ηHᵣ(x) < S(b) − ηd⁺

for every admitted (x,r). The same b is used at all weights. For a continuous G the right limit here reduces to its point value. Left continuity alone permits a jump immediately to the right, so replacing d⁺ by the point value would need further justification.

The resulting M is an interval by affine comparison. There is a repayment maximum whenever R is nonempty. Maximize the continuous linear score on the compact repayment graph closure, project its maximizer, and use closedness of R and h≥G(w) to weakly improve its score at the projected actual point. Each η in M has a larger weight in M. The strict advantage against every D persists since d⁺≤H_D(x) there. The R maximum at η is separated from the missing line by a positive number m. At u>η, its worst possible erosion is bounded above by (u−η)(d⁺−G(y₀−κ)). For u sufficiently close to η this is less than m. Finally η=0 always has a maximizer. Thus M is empty, (a,b'), [a,b'), (a,∞), or [a,∞), with a≥0 and a>0 whenever included. A finite right endpoint b' is always excluded and exceeds a.

Lean declarations are QR01.Game.lower_closed_left, repay_max_left, edge_in_plot, missing_right_left, and QR01.World.no_opt_left and shapes_left. Left continuity suffices even though the older continuous-damage proof assumes more.

### An actual primitive market attains the countable bound

Use jumpLin from QR02ExistCounter, changing only the damage function. This is a regular primitive market with free equilibrium (p,x,z)=(5,3,1), claims L=1, φ₀<κ, and R admitted at all x in [0,3]. By single-valuedness of the priority response, only R is admitted. The sanctioner's value at a quantity x is

    2+x−ηG(w(x)),      w(x)=1+x(8−x).

For n≥0 put qₙ=2^(−n), and define the globally strictly increasing function

    z(w) = max(0, 4−√(max(0,17−w))),
    J(w) = sup({0} ∪ {5qₙ²/2 | w(qₙ)≤w}),
    G(w) = w + max(2z(w)², J(w)).

In Lean Real.sqrt is zero on negative inputs. The supremum defining J is bounded by 5/2 and has a nonempty indexing set. The two arguments of the maximum are nondecreasing, so adding w makes G strictly increasing. At w(x) with x in [0,3], z(w(x))=x. Therefore G(w(x))≥B(x)=1+8x+x². For q=qₙ and 3q/4≤x<q, all active terms of J come from qₘ≤q/2 since w is strictly increasing on the physical interval. Hence J(w(x))≤5q²/8≤2x² and G(w(x))=B(x). In contrast, at x≥q the current jump is active, giving G(w(x))≥w(x)+5q²/2.

Write η(t)=1/(8+2t) for t>0 and multiply every value by 8+2t. The scaled actual score is at most

    I(t,x)=(8+2t)(2+x)−B(x)=I(t,t)−(x−t)².

For t in [3q/4,q), x=t attains this bound and globally maximizes the actual score. For t in [q,33q/32] the supremum equals I(t,q), approached as x increases to q from below, and no quantity attains it. For x<q the squared loss exceeds (t−q)². For x>11q/10 it again exceeds (t−q)², since x+q>2t. On [q,11q/10] the jump lowers the scaled score by at least 5q²/2−2(11q/10)²≥q²/20, greater than (t−q)²≤q²/1024. The proof takes a closure limit to exclude an optimizer at any intermediate value.

Define aₙ=η(33qₙ/32), bₙ=η(qₙ), cₙ=η(7qₙ/8), dₙ=η(3qₙ/4). These satisfy

    0<aₙ<bₙ<cₙ<dₙ<aₙ₊₁.

The whole closed interval [aₙ,bₙ] lies in M, and every weight in [cₙ,dₙ] has an optimizer. The closed intervals are certified subsets, without any claim that these are the exact endpoints of the maximal components. A connected subset of the real line containing bₘ and bₙ for m<n would contain cₘ. Therefore the components at the points bₙ are all distinct. The upper bound just proved implies exactly countably infinitely many components. This is a change in existence. It involves no alternation of unique R and D labels.

Lean declarations in QR02.Islands include strict, before, regular, all_repay, expose, missed, attained, jumps, interlace, component_interval, infinite_components, and countably_infinite. All comparisons use real variables, including on the interiors of the stated intervals.

## 3. Priority repayment and the number of switches

All theorem names below are in QR01 unless otherwise specified. R has Boolean label true. The net revenue is ρ(x), oil surplus is S(x), debt receipt is L and war damage is Hᵣ(x) = G(y₀ + ρ(x) − cᵣ). Put d = φ₀ − κ and F = ρ(x_f). A switch is measured by the original definition Changes applied to OnlyT. Exactly means an exhibited word of length n+1 and exclusion of every longer word by its prefix. No individual quantity is asserted to be unique.

### A. Upper bounds with no attainment assumption at intermediate weights

For a < b choose a maximizer at each of the two weights. Compare these same policies at a and b and add. This gives H(b) ≤ H(a). If the observation at a has a sole label and the observation at b has the other label, then the inequality is strict. Indeed the later policy loses strictly at a, whereas the earlier policy need only lose weakly at b. This proof allows ties within a label, missing optima elsewhere, and discontinuous nondecreasing G. See Game.priority_harm_antitone and Game.harm_strictT.

For d ≤ 0, priority removes only default outcomes weakly dominated by repayment at exactly the same quantity. Every priority optimizer is therefore an original optimizer. Every original R optimizer survives. With positive L both optimizer sets coincide. When L=0 the first two inclusions still suffice. For d<0, a sole D remains a sole D in the original problem, whereas any R observation supplies an R optimum for that problem. Apply Game.no_return when free R is possible, and Game.interval to the R observations surrounding a sole D when free R is impossible. The longest words are RD and DRD respectively. For d=0, the debtor's current utility and feasibility coincide under both actions, so its priority choice is constant over all quantities. See Game.priority_to_opt_front, priority_front_R, priority_interval and priority_equal.

For d>0 and strict free D, a sole D followed by an R optimum x implies ρ(x)+d<F. To see this, let y be the earlier D optimizer. Strictly decreasing damage across opposite observations forces ρ(x)+d<ρ(y). If ρ(y)≥F, free D enjoys weakly larger surplus and weakly smaller damage, and is itself optimal at that earlier weight. Applying the same comparison to free D proves the desired inequality in this case too. Thus F≤d excludes DR, including at equality. See Game.reversal_topT and priority_small.

### B. Free repayment when d>0

The primitive market matters. Suppose free R is feasible as a best reply, including a free tie. From an actual strict-D quantity x move right until the first R-best quantity z. This point exists because the R-best set is compact. Necessarily ρ(z)<ρ(x) by single crossing and strict D at x. By continuity choose x<y<z with revenue midway between those endpoint values. Then y is still strict D, S(y)≥S(x), and its damage is weakly smaller. Optimality of D at x forces S(y)=S(x). At positive weight, strictly increasing G precludes an optimal D even if the existence of an optimizer is unknown. At zero weight free R maximizes surplus plus claims. Hence strict G permits no sole D, even without strictly increasing S or continuity of G.

For weak G, the price at y must be strictly below that at x. Otherwise price monotonicity forces equal prices. The bound C(y)−C(x)≤p_f(y−x) from convex cost and free supply, with p(x)≥p_f, would imply ρ(y)≥ρ(x). A strict price fall together with equal maximized surplus implies zero purchases at x by evaluating the old purchase at the new price. Hence S(x)=B(0), a lower bound on the surplus of every later R policy. If D is the sole outcome at the first weight and R is optimal at a higher one, this R policy has weakly lower damage, weakly greater surplus and nonnegative claims. It would win or tie already at the first weight, a contradiction. This cuts the primitive-market bound from RDR to RD. The proof applies directly to all worlds satisfying the original standing assumptions. It does not assert the new RD bound for arbitrary reduced games with an exogenous nondecreasing S.

Lean declarations are Game.priority_later_D, Game.priority_later_tie, Game.priority_strictG_no_change, World.zero_purchase_of_plateau, World.priority_D_zero_purchase, World.noReturnT_freeRepay and World.priority_bounds.

Two families attain RD with optima at all weights and both free indifference and strict free repayment.

* WeakFree.sharp uses demand 4−p by third countries, zero purchases by the sanctioner, zero costs, capacity 3, and reply threshold b in [3,4). Then ρ(x)=x(4−x), d=5, L=1 and G(t)=max(0,t−5). Every D policy has zero payoff. The best R value at the embargo is 1−η. At η=1 both outcomes are globally optimal. The free tie occurs at b=3.
* ActiveFree.sharp has L=0, benefit min(z,1/2), residual demand max(4−p,8−5p), zero costs and capacity 4. The free equilibrium is (p,x,z)=(9/10,4,1/2). At price one an interval of purchases is optimal, with market clearing determining the purchase at given exports. The reply threshold is b in [18/5,4). At prices at or below one, revenue is at most 18/5. Actual D requires a price above one, zero purchases, and has zero payoff. Quantity two induces such a D. Every R has damage at least one and surplus at most 1/20. Free R wins strictly against D at zero and every R loses at weight one. R's compact domain and D's constant payoff give existence everywhere. Free indifference occurs at b=18/5.

### C. Zero claims and strict free default

If d>0 and L=0, a sole R followed by a D optimum would imply ρ(y)<ρ(x)+d for the later D quantity y and the earlier R quantity x. If F≤ρ(x)+d, free D weakly dominates x. Otherwise there is a quantity z≥x with ρ(z)=ρ(x)+d by continuity from x to free exports. Its revenue is strictly higher than that of y, hence z induces strict D. It matches x in damage and weakly exceeds it in surplus. Both cases contradict sole R. Thus the longest possible word is DR and for F≤d there is no sole R. The latter excludes every change, even if maxima do not exist at some weights. Statements are World.zero_claims and Game.no_onset_zero. For d>0 Lin.no_claims_back realizes DR with strict continuous damage. For d<0 Lin.no_claims_front realizes DRD without altering damage. Neither example charges a positive debt receipt.

### D. Curvature restrictions under strict free D and d>0

The arguments below adjust the budget matching proofs in [QR01Four](QR01Four.lean), [QR01Rising](QR01Rising.lean) and [QR01Falling](QR01Falling.lean). They compare actual feasible pairs, preserving the priority eligibility tests. The comparison uses two hypothetical policies at equal damage, one matching each observed budget.

For a sole R at x followed by sole D at y, set v=ρ(x)+d and w=ρ(y), so w<v. If v≤F and a lower revenue ρ(z)≤w−d is available at the required side of x, interpolation yields D at y′ with revenue v and R at x′ with revenue w−d. The matched D is strict because v>w. The matched R is allowed even at a tie by downward closure of R. The first R wins against y′, and the second D wins against x′. Subtracting yields S(y′)−S(y)<S(x)−S(x′) at equal revenue increments v−w. A rising surplus-to-revenue secant order forbids it. With concave total demand, concave net revenue and convex surplus give the same contradiction, including a possibly declining segment of revenue. On that branch the matched points obey x′<x≤y<y′. The concave revenue secants give y′−y≥x−x′, and convex surplus gives the reverse of the strict comparison. An earlier D supplies v<F by part A, and a later R supplies the lower revenue witness. This excludes DRDR. The High test supplies the upper match without an earlier D, and Low the lower match without a later R.

For D followed by R, the analogous matches at budgets w>v imply S(x′)−S(x)<S(y)−S(y′), contrary to falling secants. The earlier R and later D in RDRD guarantee both matches. In particular, the extra later D is strictly below v in revenue and ensures strict admissibility of D at v. The negated primitive High and Low tests supply the needed matches for shorter words. These results do not require continuity of G. A further version with just weak D at the low budget may rely on the virtual D at the excluded boundary. Game.MirrorLow retains that refinement when G and S are continuous. A strict D defeats the matched R strictly, so weak dominance against virtual D by an observed R suffices. The distinction is essential for discontinuous G.

In World, High tests D-best at revenue F−d and Low tests R-best at d. In the more general Game the latter revenue is ρ(0)+d. Both use weak best replies, irrespective of priority for actual trading. The longest attainable unique-label words, under strict free D and d>0, are given in the table.

| High | Low | Concave demand or rising secants | Falling secants |
|---|---|---|---|
| false | false | RDRD | RD |
| true | false | DRD | DRD |
| false | true | RDR | RDR |
| true | true | DR | DRDR |

With both secant orders there are at most two changes and either DRD or RDR is attained in some economy. Upper-bound statements are Game.no_onsetT, Game.finerT, Game.risingT, Game.fallingT, World.finer_primitiveT, World.three_changes_primitiveT, World.mirror_upperT and World.one_directionT. They apply even across gaps. Exact examples are natural_both_exact, mirror_both_exact, flat_both_exact, small_both_exact (F=d), and Lin.below_both_exact (F<d). Each uses one economy in which both rules have the same optimizers and every weight has one. The witnesses use the perturbation theorem below.

### E. A uniform-in-budget perturbation for a finite word

Start with identity damage, positive d, and a regular market. For every quantity x at a common best reply assume a constant K>0 exists such that for arbitrarily small positive revenue increments δ there is a quantity y with ρ(y)−ρ(x)=δ and S(y)−S(x)≥δ/K. A sufficient primitive route is strict free D and the bound ρ(y)−ρ(x)≤K(S(y)−S(x)) for all x≤y. This follows by interpolating to the free quantity. If there are no ties the condition is vacuous. All ties have a common D budget a by strict single crossing.

For e>0 use

$$
G_e(t)=t+\frac{\max(0,\min(e,a+e-t))^2}{2e}.
$$

This function is continuous and strictly increasing with 0≤G_e(t)−t≤e/2. The Lean bound uses the sufficient upper estimate e. At t=a+δ with 0<δ<e its damage increment from a is δ²/(2e). At any finite η≥0 choose δ<e/((η+1)K+1). The gain δ/K outweighs the damage penalty. Every D at indifference therefore loses to an actual strict D at higher revenue. Original existence under continuous damage gives an optimizer. Since none can be an excluded D, the two optimizer sets coincide and priority existence holds at all nonnegative weights.

Each strict observed label at a fixed weight has a positive payoff margin against all points of the opposite branch by compactness of that branch under the original weak-choice rule. The change in each payoff lies between −ηe and zero. A margin m>0 therefore suffices for every e<m/(η+1). Intersect finitely many positive tolerances to preserve all witnesses simultaneously. The threshold and market functions do not depend on e. This proof establishes no uniform tolerance over infinitely many witnesses. For a general economy the word need not be maximal. Where the upper bound matches, JointExact records maximality, optimizer agreement, and existence together.

The formal path uses Game.EdgeRise and Game.edgeRise_of_slope, QR02.Switch.smooth_close and smooth_gain, Game.exists_threshold, tune_opt_strict, label_margin, tune_preserves, tune_agree, tune_word, World.recover_patterns, World.JointExact. The World-level theorem assumes positive claims in order to package World.Strict. The Game lemmas do not need positive claims and Lin.no_claims_back uses this distinction. The chosen slope constants are A in the linear family, 8 when revenue in the square-root coordinate is t²(4−t), and 1 in the flat family.

### F. Arithmetic cross-check

The [rational word check](checks/check_words.py) uses no numerical optimizer. A strict D certificate uses either the free point or the boundary coordinate plus e/10, never D at the boundary. R uses an endpoint of its closed branch. For opposing policies, identity damage gives a payoff upper bound since η≥0 and tuned damage lies above identity. The difference from the candidate payoff is a polynomial of degree at most three in the relevant coordinate. On an interval [l,r], put h=(r−l)/3. Its cubic Bernstein coefficients are f(l), f(l)+h f′(l), f(r)−h f′(r), f(r). Positivity of all four implies positivity everywhere by the Bernstein basis. Otherwise the code bisects the interval and repeats. All arithmetic uses exact fractions. At e=1/1,000,000 this verifies 36 chosen weights in 13 examples, with smallest certified slack 1/32. Inverting the first word triggers rejection. The perturbation theorem and existence over the whole continuum are proved in Lean separately. The arithmetic check certifies this common width separately.

## 4. Boundary checks, sharpness and claims

### No trade, zero claims and constant costs

The embargo $x=0$ gives zero net oil revenue in World. It is the minimum-resource endpoint, though it need not be the only minimizer. With positive $\delta$, the lower current cost of repayment and strict single crossing imply that R is possible somewhere iff it is best at the embargo. If the two current costs are equal, current feasibility and payoffs coincide across actions at each resource level. The future comparison has constant sign, with an exact tie resolved as R by T. Hence no opposite sole labels can occur. If R can never be induced then only D can be observed when a policy is attained. For continuous damage there is an optimizer at every weight in that case. Zero claims and equal costs can create extensive indifference under O.

With $\delta <0$, $L>0$, an excluded D always loses strictly to R at the same quantity. The baseline classification therefore transfers under its stated hypotheses, including its endpoint and singleton cases. In particular with continuous strictly increasing damage and R available at free trade, test whether R is best at gross resources $y_0+\kappa -\phi _0$. If yes then R is the sole outcome for all weights. If no then some positive threshold separates R-only below from D-only above with both at the threshold. When R is unavailable at free trade the admissible R branch may be empty. Otherwise apply the original pivot and interval tests with $r=R$, then transfer both occurrence and exclusivity pointwise. The same argument cannot simply be applied to the deleted high-cost D action if $\delta >0$. The T-specific attainment test is needed. With $L=0$, the one-way dominance argument for the upper bound still works for $\delta <0$ but strict elimination is lost.

### Intervals of ties and uniqueness of the allocation

In WeakFree.neutral take the free-tie economy with response cutoff 3, set the claims and damage to zero and retain third-country net demand $4-p$. All payoffs are zero. At every weight T selects R at quantities 0 and 3 and D at 2. Every admitted policy is optimal. In the original WeakFree economy with cutoff 3, a unit claim and damage $\max(0,w-5)$, every $1<x<3$ induces an optimal D at every $\eta >1$, and R loses strictly. Hence even a sole outcome leaves a continuum of optimal quantities. These are World examples, via neutral_regular, neutral_opt, interval_both and sole_many. They address sanctioner indifference, which survives a deterministic debtor choice.

For positive $\delta$ and free R, suppose an actual D policy is optimal at $\eta >0$. Zero home purchases, proved above, give the least intercept $B(0)$. Every other admitted policy has intercept at least as high. For that policy to lose weakly to D at positive weight it must have weakly higher damage. Thus the advantage of the observed D over every competitor is nondecreasing on the future ray. Every later optimizer was optimal at the initial weight. Sole D persists without gaps even if damage jumps. This is World.persistent_default and persistent_only. At zero, free R already weakly wins, so a sole D cannot start there.

### Edge cases in the baseline model

* With free indifference and $\delta >0$, the O upper bound is two, from Review.weakRepay. The Lin.back variant with rh set to 3 gives O sole labels R,D,R at 0,1,3. Strictly increasing identity damage gives T no changes, with R alone at zero. Lin.freeTie_exact proves both exact counts. The corresponding free tie on the $\delta <0$ side attains one change, as does a separate strict free R market. Lin.front_strict_D attains two.
* In the tangent example $\rho (x)=x(4-x)$ reaches 4 only at 2. Set the response cutoff to $4+e$. At $e=0$ the single R quantity supports a D,R,D word. At any $e>0$ there is no admissible R anywhere. Review.tangent_priority transfers the count via positive claims and proves D-only throughout for all positive perturbations. Review.arbitrarilyClose is the original neighborhood comparison. Robustness for a fixed finite list of observations under the stated robustness hypotheses cannot be used to assert robustness at this double root.
* The two linear missing intervals, including their excluded endpoints, are proved in QR02ExistExamples. The back3 right ray uses Review.backThreeGap for one inclusion. A missing optimum is never counted as a label.
* In the falling class, replacing failure of Low by weak D at the low counterfactual can fail at an exact tie when damage jumps. QR02.MirrorCheck.counter and labels give D for $\eta \le 5/2$ and R for $\eta \ge 5/2$ as occurrence sets. Both occur at the meeting weight. The example has a genuine optimizer throughout. The original negated-Low test is unaffected.

### Infinite switching with no intervening failure

The construction in [QR01Wave](QR01Wave.lean) and [QR01Endless](QR01Endless.lean) uses $0<a\le 1$, gap coordinate $s=4-p$ in $[0,1+a]$, claims 1 and identity damage. The market delivers surplus $1+s$ and revenue $s^2/4+s^4\cos(2\pi /s)/300$ on $0<s\le 1$, extended by 0 at zero. Above 1 revenue is $19/75+(s-1)^2/4$. The debtor cutoff is $\delta =19/75$. Under O both replies are eligible at 1. At integer $k\ge 2/a$ the best D has $s=1+2/k$. Relative to that score the R loss is $k$ times the sum of $(s-2/k)^2/4$ and the oscillatory term. At odd $k$ the latter is negative at $s=2/k$. At even $k$ a negative cosine requires $|s-2/k|\ge s^2/8$, giving the positive lower bound $s^4(1/256-1/300)$. At zero or a zero of the cosine the remaining square is positive. At the center the cosine is one. These strict integer observations use the earlier kernel-checked trigonometric proof.

For **every** finite $\eta \ge 0$, set $t=\min(a,1/(1+\eta ))$. Replacing the deleted D at 1 by the strict D at $1+t$ raises the objective by $t-\eta t^2/4>0$ because $t>0$ and $\eta t\le 1$. Continuity gives an O maximizer, every such maximizer survives deletion, and any T maximizer must also tie that value. Thus the entire policy sets coincide, including cap, price and purchases, at every nonnegative weight. For each $\varepsilon >0$ choose $a=\min(1,\varepsilon )$, so $\rho (X)=\delta +a^2/4\le \delta +\varepsilon$. Choose the first integer of either parity above $2/a$ and take consecutive integers. QR01.unbounded_total has the quantifier order $\forall \varepsilon >0,\exists W,\forall \eta \ge 0$ for existence and $\forall n,\forall r$ for the two switching predicates in that same world. The bound is a class statement. It does not predict unlimited changes for every economy above the threshold.

### All admissible demand divisions

Here World.Division keeps the debtor, production cost, capacity, damage, discount and aggregate demand on the relevant price interval fixed. The home purchaser and the rest of world may split that demand differently. The new debt share lies in $[0,1]$. Assume a regular base market with SingleDemand on the specified price range, strictly increasing continuous damage, positive debt value $\kappa +\beta _h B$, and strict free default. For **every** regular such division there is no D-only then R-only iff

$$
y_0+\rho(X)-\phi_0 \leq y_0+\rho(y)-\kappa \qquad\text{for every R-admissible }y.
$$

The condition is vacuous if repayment is impossible. In the forward comparison an observed reversal would contradict the strict resource inequality from comparing the observed policies with free D. Conversely take a violating R point with damage $H_R$ below the free D damage. By continuity and closedness of the R domain a terminal segment $[s,X]$ has no R and D damage greater than $H_R+e$, where $e$ is half the initial damage difference. Let $M=|H_R-G(y_0-\phi _0)|$, $l=(M+e)/(M+2e)$ and $t=1/(M+e)$. Then $0<l<1$, $1-l<te$, $tM<l$. The construction in [QR01Split](QR01Split.lean) implements a continuous nondecreasing home surplus vanishing through $s$ and equal to a sufficiently small positive $\lambda$ at $X$, with claims $\lambda l$. At zero free D wins strictly against R. At $\lambda t$ the chosen R beats every D, using the first inequality above $s$ and the second below. The compact R domain attains its maximum. This proof needs no attainment on the D branch away from zero.

For $\delta >0$ and some R, the condition becomes $\rho (X)\le \delta$ by downward closure to zero. For $\delta <0$ with some R and free D strictly above the consumption floor, use the equivalent weak-D test at $y_0+\rho (X)+\kappa -\phi _0$. The inequality over all R remains the appropriate version without that slack. See World.guaranteed_priority_iff, guaranteed_priority_front and guaranteed_priority_back. They parallel the original World.guaranteed_iff for O. The later oil test for proportional buyers uses a narrower class of divisions and needs its own necessity proof.

## 5. Domestic oil, public funding and policy switches

All declarations below are in QR02.Oil unless indicated. All numeric examples are theoretical.

### Equilibrium and accounts

Let 0 < d < A < 4d and 0 < θ < 1. Domestic firms maximize ps−s²/2 over s≥0. Residents maximize 2dc−c²/2−pc over c≥0. The sanctioner has gross benefit Az−z²/(2θ) on z≥0, and the third country has net benefit Ay−y²/[2(1−θ)] on signed net purchases y. Both face P. An exporter maximizes (P−p)x on [0,q]. Both prices are nonnegative. Market clearing means s=c+x and x=z+y.

Completing squares gives the unconstrained quantity and its positive part for a nonnegative choice. P>A would force z=0 and y<0. Hence P=A−x. If p>2d, then c=0 and x=p>2d. The margin would be negative by A<4d, contradicting optimality against zero. Thus p=d+x/2, s=p, c=d−x/2, z=θx, y=(1−θ)x. The margin is A−d−3x/2. For every q≥0 this gives the unique allocation with x=min(q,X), X=2(A−d)/3. At q=0 the price of an auctioned permit can be any ℓ≥A−d. For q>0 it is unique. The price-taking permit formulation with ℓ≥0, ℓ(q−x)=0 and free nonnegative trading at net spread P−p−ℓ is equivalent, and ℓx=(P−p)x even when q=0.

Oil accounts are measured from the embargo. The producer dividend increases by dx/2+x²/8. The export auction yields (A−d)x−3x²/2. Domestic consumer surplus changes by −dx/2+x²/8. If both revenue streams go to the government then F=xP−dx/2−3x²/8, national oil welfare W=xP−dx−x²/4, and the sanctioner's surplus S=θx²/2. Domestic payments cancel in W. F increases on the entire feasible interval exactly when 5A≤8d. In every economy, the interval from 2(A−d)/5 to min((4A−2d)/11,X) has positive length. On it loosening the cap strictly raises F and S and strictly lowers W. These signs are about the oil sector alone.

### Exogenous ownership and post-trading transfers

The state owns fraction τ of the producer and retains fraction μ of the auction receipts. Remaining income is distributed to residents. Both shares lie in [0,1]. Funding becomes F(x)=kx+hx² with k=τd/2+μ(A−d) and h=(τ−12μ)/8. It is nonnegative on [0,X]. The fiscal and resident accounts sum to W. The only imputed cost compatible with every price and fiscal observation is C=xP−F on this interval. Convexity requires h≤−1. Given convexity, an exporter facing the fixed free price P(X) optimizes over [0,X] at X exactly when k+(2h+1)X≥0. These conditions are jointly necessary and sufficient for this representation. The proof compares endpoint profit with each lower quantity. A negative terminal slope is contradicted by a sufficiently close quantity below X.

If τ=0 and μ=1, C remains convex. But at the free price, imputed profit is x(X−x)/2. It is positive at X/2 and zero at X. With τ=1 and μ=0, both C convexity and F concavity fail. Neither case invalidates direct reduction to a game, since the competitive allocation and the accounts were derived independently.

The determinant comparing surplus per unit of fiscal revenue over a<b and c<e is

    [S(e)−S(c)][F(b)−F(a)] − [S(b)−S(a)][F(e)−F(c)]
    = θ k (b−a)(e−c)(c+e−a−b)/2.

Thus Rising holds exactly when k>0 and k+2hX≥0. Falling is impossible. Indeed strict growth rules out k=0, and consecutive half-intervals then give a strictly positive determinant. This also excludes the joint Rising and Falling hypothesis in Section 3. Shape holds exactly when h≤0. When h>0, Rising holds. Hence for every allowed pair of shares, under regular debt preferences, nonnegative claims, monotone damage, costlier current default and strict default at free trade, neither rule permits D→R→D→R or four changes from either initial outcome. This bound concerns unique observed labels. It applies even if some weights have no optimum. The bound is attained in this family at full shares.

### Sharp examples in one oil economy

Set (d,A,θ)=(41/2,53/2,1/2), so X=4, F=65x/4−11x²/8, S=x²/4. The previous Lin debtor construction supplies (φ₀,Δ,e,rh,B,fl,α)=(31,−30,1,27,30,1/2,13/64), with βh=1/2 and L=13/4. Only the debtor part of Lin is used. Its best-response cutoff F=27 is reached at x=2. R is available on [0,2], D on [2,4] in the optimistic case and on (2,4] under repayment priority.

With G=id the two branch payoffs are strictly convex. Their four endpoint lines are 13/4−31η, 17/4−58η, 1−28η, 4−44η for R0, R2, D2, D4. The optimistic label changes from R to D to R to D at 1/56, 3/52, 3/4 with ties at each boundary. Repayment priority removes D2. Thus the first two ties remain, R alone is optimal at 3/4, and no optimum exists above 3/4.

For G(t)=t+max(0,min(1,29−t))²/2, strict monotonicity and continuity hold. This leaves the repayment endpoint and D4 payoffs unchanged and can only lower other payoffs. Optimistic R,D,R,D are witnessed at 0,1/25,1/5,2. At the last weight D2 beats every repayment, which suffices for the label without requiring D2 to be optimal. For every η≥0 choose s=1/[121(η+1)]. At x=2+s the gain in surplus is at least s, the fiscal increase lies in (0,11s], and the extra damage is at most (11s)²/2. The gain strictly exceeds η times the damage increase. Thus the missing D2 cannot be optimal. Conversely any priority optimum is optimistic by strict free default and continuity. Both rules now have identical optimizers for every weight, with existence and exactly three changes.

### Lean correspondence and imports

| Module | Direct imports | Main declarations |
|---|---|---|
| QR02Oil | Mathlib.Analysis.Convex.Deriv and Mathlib.Analysis.Convex.SpecificFunctions.Basic | quad_net, quad_nonneg, equilibrium_iff, equilibrium_unique |
| QR02OilAccounts | QR02Oil | no_double_count, accounts, revenue_strict_iff, interval_divergence, opposite_effects |
| QR02OilPermit | QR02OilAccounts | permit_iff, permit_unique, embargo_permits, permit_account |
| QR02OilGame | QR02OilAccounts, QR02Spec | game_regular, game_shape |
| QR02OilFiscal | QR02OilPermit, QR02Bridge | income_total, income_of_equilibrium, shadow_regular_iff, rents_counterexample |
| QR02OilSlope | QR02OilFiscal, QR02SwitchSlope | shared_shape_iff, shared_rising_iff, shared_not_falling, shared_cover, profits_case, shared_bound |
| QR02OilShares | QR02OilSlope, QR02Physical | projection_iff, share_opt_iff, share_out_iff, share_physical_bound, shared_not_flat |
| QR02OilExample | QR02OilGame, QR01Main, QR02ExistEdge, QR02SwitchCore | Ex.bestR, Ex.bestD, Ex.admDT, Ex.linear_changes, Ex.bent_changes |
| QR02OilPriority | QR02OilExample, QR02SwitchRise | Ex.linear_outR, Ex.linear_outD, Ex.linear_outRT, Ex.linear_outDT, Ex.linear_exists_iff, Ex.linear_exact, Ex.linear_exactT, Ex.bent_exists, Ex.bent_opt_iff, Ex.bent_exact, Ex.bent_exactT |

### Scope

The foreign net position allows sales outside the attained price range. Requiring two nonnegative consumers at every price would permit additional foreign prices at embargo and requires a distinct uniqueness statement. Demand and costs are quadratic primitives. No income effects, tax distortions, strategic production, smuggling, wartime adjustment of ownership or dynamic debt choices are included. The transfer convention is exogenous. Strictly increasing state funding is not guaranteed. The three-switch bound is sharp over the whole family. Sharpness for each fixed pair of shares is not asserted. Arbitrary nonlinear markets need further analysis. A useful next lemma would derive the determinant sign under nonlinear residual demand or identify the first genuine falling-slope domestic example.

### Connecting the physical economy to the switching theorems

For any cap and equilibrium allocation the public account is $F(x)=kx+hx^2$ and the sanctioner's optimized surplus is $S(x)=\theta x^2/2$. Every $x$ in $[0,X]$ is implemented by its own cap. The inverse map takes the export coordinate of an actual allocation. The two maps preserve the debtor's best-response and priority tests exactly. Comparing all policies in both directions gives share_opt_iff, share_out_iff and share_only_eq. No choice of a convenient price on an unattained branch is used. The permit formulation has the same account even when the licence price is undetermined.

The direct market game is regular for every ownership pair, regular debtor, nondecreasing damage and nonnegative claim. Outside the case $\delta >0$ and strict free default, Game.outside_bound excludes three switches. The strictly increasing surplus eliminates D under T when $\delta >0$ and R is free-best. The O result uses the weak free-tie correction and the original interval lemma. For the remaining cost signs use the front and equal-cost results. Inside the case, shared_cover supplies either the concavity/convexity pair or rising secants. The matched-budget comparisons apply under both rules. Thus all_shares_three and shares_finer cover the full closed ownership square, including no public receipts. The rising-column words are upper bounds for all shares. The four examples below prove sharpness over the family, not for each fixed point of the square.

There is a second, more restrictive route. With full retention, the effective cost giving the same cash is $dx/2+3x^2/8$. At the free *fixed* price the imputed profit increases up to capacity $X$ since the terminal marginal profit is $d/2-X/4>0$. Demand at $P=A-x$ is $\theta x$ and $(1-\theta )x$. These primitives give a regular World with capacity $X$ and single-valued home demand. Its price, purchases, surplus and net revenue agree throughout the implementable range. World.Division then gives Oil.share_threshold under the conditions specified in Section 4 for $\delta >0$ with some R and strict free D. These divisions may change the demand split in ways that are not proportional. The price-taking representation can break for partial ownership. The direct physical equivalence remains valid.

### The endpoint theorem with arbitrary public shares

Assume $\delta >0$, strict D at $X$, and R best at some feasible quantity. The endpoint and fixed-share tests assume identity damage. The separate sharpness examples below also use explicitly perturbed damage. The last R-best point $b$ exists by compactness. Quantities above it are strict D, so both actions are weakly best at $b$, by closedness of R and the boundary lemma for D. In particular $0\le b<X$ and $F(b)<F(X)$ by strict resource ordering. A proof of the cut, including the possible $b=0$, is supplied by make_scut. It is not an extra assumed root. If $h\le 0$, fiscal concavity and strict free D imply the entire interval through $b$ is R-best. Indeed a higher resource level at an earlier point would force a higher resource level at $b$ by concavity with the free point. If $h>0$, strict growth of receipts gives the same conclusion. Both cases use the downward best-response property. See SCut.down.

For fixed label, omit the constant terms. The quantity-dependent objective is

$$
(\theta/2-\eta h)x^2-\eta kx.
$$

A positive quadratic coefficient gives strict endpoint dominance by strict convexity. A nonpositive coefficient requires $\eta >0$, $h>0$ and $k>0$, giving strict decrease on the nonnegative axis. Therefore R is maximized at 0 or $b$. D is maximized on the closed extension at $b$ or $X$. Any weak D to the left of $b$ has weakly higher fiscal revenue and lower surplus than the boundary D. Under T that boundary is excluded, so any actual D optimum must be at $X$. SCut.formulas and SCut.missing_formula encode the four comparisons. Since the same free-D line wins between any two of its winning weights by affine interpolation, T cannot have D-only, R-only, D-only. Three switches from either label would contain this sequence. Combining with the outside-case bound proves all_shares_linear_two without a free-default or repayment-opportunity premise. The four-candidate proof for full ownership is in QR02Endpoints and QR02Formula. QR02Partial proves the extra curvature and feasibility steps for partial ownership.

If R is impossible, only the continuous D objective remains under identity damage. The two-branch cut is not used there. If either the current cost ordering or the free reply differs from the assumptions of the cut, use the global bounds and the general attainment tests. The cutoff formula is not asserted outside its domain.

### Attainment in every High and Low cell of the domestic oil economy

Theorem `QR02.Oil.Cells.all_four` packages the four examples. Its predicate `Sharp` includes the regularity of the debtor, strict free default, positive claims with an interior debt share, strict increase and continuity of damage, the two counterfactual tests, existence and agreement of physical optimizers for every nonnegative weight, a word with specified initial label, and the exact number of changes under both rules.

Use the same physical market in every row, with d=41/2, A=53/2, θ=1/2 and X=4. Hence F(x)=65x/4−11x²/8 and S(x)=x²/4. F strictly increases on [0,4], with F(4)=43. Set κ=1, φ₀=δ+1, e=1, B=30, β=βh=1/2, consumption floor 1/2, α=L/16. The debtor is generated by Lin with Δ=−δ and revenue threshold F(b). This means y₀=δ+2, y₁=30+(1+F(b))/2, φ₁=30−δ/2. The exact best-reply inequalities reduce to x≤b for R and x≥b for D under the weak rule. Only x=b is a tie. Each row has 0<δ≤43, so High is equivalent to F(b)≤43−δ and Low to δ≤F(b). The reduction uses the counterfactual weak response for each test under both actual choice rules.

| High | Low | b | δ | L | width | word | weights |
|---|---|---:|---:|---:|---:|---|---|
| no | no | 2 | 30 | 13/4 | 1 | RDRD | 0, 1/25, 1/5, 2 |
| no | yes | 2 | 20 | 31/10 | 1/100 | RDR | 0, 1/27, 1 |
| yes | no | 1 | 20 | 2 | 1/100 | DRD | 0, 1/8, 1 |
| yes | yes | 2 | 10 | 2 | 1/100 | DR | 0, 1 |

Damage is smooth(a,e,t) in the Lean naming convention, with a=1+F(b) and e equal to the chosen width in the table. The first row is the unit-width bump in the preceding example. This is a continuous, strictly increasing perturbation of the identity with a zero right derivative at a. No differentiability at the junction is required. The first row uses the physical sharpness proof and the direct test calculation in `base_tests`.

For each remaining row, the linear damage payoffs are R(x)=x²/4+L−η(1+F(x)+δ) and D(x)=x²/4−η(1+F(x)). Each payoff has strictly positive quadratic coefficient 1/4+11η/8. Thus its maximum on the original closed branch occurs at an endpoint. For the perturbed damage the original linear payoff is an upper bound, and subtracting η/100 gives a lower bound. Against the maximum of the two opposite linear endpoints, use the lower bound at the following candidate policies. The strict slacks in weight order are exact fractions.

| word | candidate exports and labels | slacks |
|---|---|---|
| RDR | 2R, 4D, 0R | 1/10, 43/900, 909/100 |
| DRD | 4D, 0R, 1D | 7/4, 699/800, 673/200 |
| DR | 4D, 0R | 1, 1799/100 |

The final D candidate at x=1 in the middle row is used **only to bound the weak-rule optimum from below**. It is prohibited by priority. To verify attainment independently, at any tie b and for any ε>0 set s=min(ε/17,4−b). Then 0<F(b+s)−F(b)<ε and F(b+s)−F(b)≤33(S(b+s)−S(b)) since b≥1. Consequently the edge-rise hypothesis applies. At every finite nonnegative weight some strict D near b beats the tied D at b. By `Game.tune_agree` the two optimizer sets are equal and nonempty. This proves all the labels for the priority rule without treating any excluded candidate as feasible. The physical equivalence `Cells.physical` preserves every cap, including slack caps, by conjoining equilibrium with optimality of that allocation's exported quantity. Hence `physical_agree` transfers agreement to the full tuple (q,t,r).

Finally `Oil.full_finer` excludes DRD when Low holds, RDR when High holds and RD when both hold. In the first row the three-switch upper bound holds by `Oil.full_three`. Thus the witnesses saturate all four bounds and use a single physical market throughout. The current cost difference, revenue threshold, debt share and damage specification can differ across rows.

## 6. A fixed pair of ownership shares

This section strengthens the proportional-division theorem for full fiscal ownership, identity damage and strict free default. The fiscal ownership fractions of the exporting government here are both one. Fix the sanctioner's import share θ∈(0,1) and debt receipt L≥0, including any L=αV. Only η changes. Booleans false and true denote the optimistic rule O and repayment priority T when used as rule parameters. For repayment decisions false means D and true means R.

### Objects and quantifiers

Let δ=φ₀−κ>0. Suppose some quantity induces R and free trade induces strict D. With the original debtor regularity, the theorem make_cut supplies b, the greatest R-best quantity. At b both underlying debtor actions are best responses. Write X for free exports, B=F(b), J=F(X), a=S(b) and A=S(X). The letters A and B here are local money amounts, unrelated to the demand intercept or the face amount of debt. We have 0≤B<J and 0≤b<X. Prices, surplus and fiscal receipts use the actual competitive market.

The following quantities use the original payoff and η scales.

- u=θr(b)/2 with r(x)=x/(A_market−d/2−11x/8).
- z=(A−a)/(J−B).
- Q(t)=δt+max(a−Bt,A−Jt)−max(0,a−Bt).
- U=max(Q(0),Q(u)).

Here t denotes η. Multiply u, z and t by 2/θ to convert weights into the rescaled units used for the arithmetic comparisons. Under that conversion, Q and L are also multiplied by 2/θ. All boundaries include the case b=0. In particular uB=a even then, and 0≤u<z because r(b)<r(X), J>0 and θr(X)J/2=A.

### The pointwise classification

Add t(y₀−κ) to all four endpoint scores. The two R scores become L and L+a−Bt. The two D scores become δt+a−Bt and δt+A−Jt. The full-ownership endpoint inequality is QR02Endpoints.endpoint_strict. The eligibility and value tests are in QR02Formula.Cut.formulas. The score of D at b is used as a supremum candidate under T, even if b=0. It beats the candidate at X exactly when z<t. The difference between the D supremum and R maximum is Q(t)−L. Thus

- R is optimal iff Q(t)≤L under either rule.
- D is optimal iff L≤Q(t) and, under T, t≤z.
- D alone is optimal iff L<Q(t) and, under T, t≤z.
- R alone is optimal iff Q(t)<L or the rule is T with z<t and Q(t)=L.
- Under T a maximum is missing precisely if z<t and L<Q(t). Under O it always exists.

For t>z the equality Q(t)=L is delicate. The deleted D endpoint cannot provide an actual D policy. The R maximum is attained and R alone wins. At t=z the endpoint X achieves the same D score as b, so a tie with R gives both labels even under T.

### Fixed-share reversal theorem

There exist nonnegative t<s with D alone optimal at t and R alone optimal at s iff

1. δ<J,
2. L<U, and
3. δ<B, or Q(z)<L, or all three exceptional conditions hold together, namely T, δ=B and Q(z)=L.

This is Cut.fixed_reversal_iff. There is no condition requiring a choice of shares or the existence of optima at intervening weights. For the proof note that Q equals A−a+(δ−J+B)t on [0,u], A+(δ−J)t on [u,z], and a+(δ−B)t on [z,∞). The identities follow from uB=a and z(J−B)=A−a. Since B≥0 the formulas also work for B=0. The revenue bound Cut.small excludes δ≥J. For δ<J the middle segment strictly decreases. Thus Q≤U on [0,z]. If t>z, Q(s)<Q(t) requires δ<B, so Q(t)≤Q(z)≤U there as well. In either case L<U.

Assume now δ≥B. The final segment is nondecreasing. For any t<s with Q(s)<Q(t), the value Q(s) cannot be below Q(z). This follows immediately if s≥u. When s≤u the strict comparison forces a negative initial slope and Q(s)≥Q(u)≥Q(z). An R-only observation therefore implies Q(z)<L except when priority removes D at s>z with Q(s)=L. In that case δ>B gives Q(z)<Q(s), leaving exactly the stated δ=B exception.

Conversely, L<U supplies t equal to 0 or u, with D alone optimal under both rules. Both potential t are strictly below z. If δ<B, choose s at least z and strictly greater than (a−L)/(B−δ). Then Q(s)<L. If Q(z)<L choose s=z. In the exception choose s=z+1. That gives Q(s)=L at a weight strictly beyond the point of attainment for D. These choices prove sufficiency, including the new R-only observation at equality.

### Total existence and a strict gain from priority

Both rules have optimizers at every nonnegative weight iff δ≤B and Q(z)≤L. Indeed the entire open tail (z,∞) must have Q(t)≤L. A positive last slope violates that bound for large t. At zero slope it is just the value at z. A negative slope and Q(z)>L violate the bound, for instance halfway between z and (a−L)/(B−δ). The converse follows from a nonpositive slope and the bound at z.

By subtraction of the two fixed-share reversal criteria, T gives a D-only to R-only change absent under O iff δ=B, Q(z)=L and L<U. This implies total existence. The three conditions actually reduce to just δ=F(b) and L=S(b). Indeed if δ=B then the tail is flat at Q(z)=a and the middle segment decreases strictly from u to z because B<J and u<z. Hence U≥Q(u)>Q(z)=a, proving that L<U is automatic once L=a. The reduction is formalized by Lines.exceptional_gap and Cut.gain_simple_iff. In particular the gain is possible even when every policy problem has a solution.

A primitive instance uses the market Ex.w with d=41/2, demand intercept 53/2 and θ=1/2. Use the debtor of Lin(53/2,4,28,−27,1,27,30,1/2,1/16) and debt discount 1/2. The receipt is 1. The debtor threshold is revenue 27. With X=4 and b=2, one gets B=δ=27, J=43, a=1, A=4, u=1/27 and z=3/16. The Q segments have formulas 3+11t, 4−16t and 1. Hence both rules allow R exactly on [3/16,∞). O permits D at every t and thus has zero changes of the sole label. T permits D exactly on [0,3/16], producing exactly one change D to R with a joint optimum at the boundary. This is an increase in observed sole-label changes even though the priority policy set is smaller.

### Lean map

All names are relative to QR02.Oil.

| Subject | Source | Declarations |
|---|---|---|
| Three pieces, extrema, witness choices | QR02FixedLines | Lines.left, mid, right, before, later_floor, necessary, reversal |
| Primitive parameters, endpoint difference | QR02Fixed | Cut.lines, Cut.difference, Cut.edge_iff |
| Four states | QR02Fixed | Cut.out_R, Cut.out_D, Cut.sole_R, Cut.sole_D |
| Reversal at fixed shares | QR02Fixed | Cut.fixed_reversal_iff, Cut.fixed_priority_gain |
| Nonattainment and total existence | QR02FixedExample | Lines.no_gap_iff, Cut.fixed_exists, Cut.fixed_total, Cut.gain_total |
| Two-equality reduction | QR02FixedSimple | Lines.exceptional_gap, Cut.gain_simple_iff |
| Witness and sharp counts | QR02FixedExample | Gain.debt, Gain.cut, Gain.constants, Gain.paths, Gain.example_gain, Gain.exact_gain |

All statements require the stated primitive assumptions. None asserts the same thresholds under a different damage function or partial fiscal ownership. The threshold test addresses a D-to-R reversal. It does not by itself classify all longer words.

## 7. A free-income test and a fixed-ownership test for arbitrary retained shares

Assume debtor regularity throughout. The results in QR02AllOwnership and QR02AllOwnershipFixed allow all producer fractions τ and licence-rent fractions μ in [0,1], with identity damage. Put δ=φ₀−κ>0 and let X denote free exports. Keep the aggregate demand curve and domestic market fixed. Denote fiscal receipts by H(x)=kx+h x², with k=τd/2+μ(A−d) and h=(τ−12μ)/8. The importer share θ splits foreign demand proportionally. It changes sanctioner surplus S(x)=θx²/2 without changing H. The creditor share α affects L=αV, for a given V>0.

### Existence of a reversal for some pair of shares

Under repayment priority there is a choice of θ∈(0,1), α∈[0,1] with a D-only outcome followed by R-only if and only if all three tests hold.

1. Repayment is a best response at income y₀.
2. Repayment is not a best response at income y₀+J.
3. J>δ, where J=τ(dX/2+X²/8).

Indeed X=2(A−d)/3 makes free permit rents zero, giving J=H(X). If repayment is a best response under free trade, strict damage rules out the required change under priority. When a later repayment can be observed, repayment is also a best reply at zero exports by downward closure in receipts and feasibility of default. The small-revenue result excludes J≤δ. These arguments include zero public receipts. The lean declarations are QR02.Oil.free_income, tau_test and permit_invariance.

Conversely, these tests give the last repayment quantity b through make_scut. Put B=H(b). Then J>B≥0. Since k≥0 and k=0 forces τ=μ=0, one has k>0. From X(k+hX)=J>0 we get k+hX>0. Hence k+hx>0 for every x in [0,X]. Put r(x)=x/(k+hx), which satisfies r(x)H(x)=x² even at x=0. For b<X the cross-product difference is k(X−b)>0, giving r(b)<r(X). This is the key extension to arbitrary retained shares. It covers either sign of h without requiring a convex-cost representation of the fiscal account.

Choose any M with

    r(X)δ < M < r(X)δ + [r(X)−r(b)]·(J−δ).

Set θ=min(1/2,V/M) and α=θM/(2V), so both lie strictly between zero and one. At η=θt/2 subtract the common constant and divide by θ/2. The repayment endpoint scores then equal M and M+b²−tB. The two default scores equal b²+t(δ−B) and X²+t(δ−J). At t=r(b) the latter wins strictly over all three others by the upper bound on M and r(X)>r(b). At t=r(X) the repayment score M strictly beats both default scores by the lower bound and B≥0. These comparisons yield the same strict reversal under both rules. They do not require attainment at intermediate weights. In the branch with strict free default and some inducible repayment, exclusion for every θ and α is equivalent to J≤δ under each rule. See SCut.normalized_reversal, SCut.reversal and shares_proportional_guarantee.

### Fixed shares

For the same cut, use original weight units. Set a=S(b), Aₛ=S(X), u=θr(b)/2 and z=(Aₛ−a)/(J−B). The ratio comparison yields uB=a and u<z. The common four-line analysis applies with

    Q(t)=δt+max(a−Bt,Aₛ−Jt)−max(0,a−Bt),    U=max(Q(0),Q(u)).

SCut.difference gives the default-minus-repayment score Q(t)−L. SCut.edge_iff says that the free default is at least as good as the limiting default precisely up through t=z. Consequently R occurs iff Q(t)≤L, while D occurs iff Q(t)≥L and either the rule is optimistic or t≤z. For fixed L≥0 a D-only to R-only reversal occurs iff δ<J and L<U and at least one of the following holds.

- δ<B.
- Q(z)<L.
- The rule is priority, δ=B and Q(z)=L.

The proof instantiates Lines.necessary and Lines.reversal, using the same interval argument as the full-ownership case. Under priority the equality case can add a reversal. The additional reversal occurs exactly when δ=B, Q(z)=L and L<U. Both rules have optimizers for all nonnegative weights iff δ≤B and Q(z)≤L, by Lines.no_gap_iff on the tail t>z. In particular the additional reversal has no missing weight. Lean declarations are SCut.fixed_reversal_iff, SCut.fixed_priority_gain, SCut.fixed_exists, SCut.fixed_total and SCut.gain_total. Their outcome predicates refer to the physical shared-receipt economy.

### Scope of licence-share invariance

The equivalence in tau_test holds after allowing θ and α to vary. Fixed-share reversals can depend on μ. An exact arithmetic check in [the retention example](checks/retention.py) holds the physical parameters and debtor at the QR02.Oil.Ex instance, with X=4, τ=1, θ=1/2, L=13/4, δ=30 and the debtor indifferent at B=27. At μ=1 we have b=2 and U−L=29/108>0, with Q(z)=25/16<L. At μ=19/180 we have b=5/2 and U−L=−1/432<0. Both have J=43. The first has a reversal under both rules and the second has none. Each set of four scores is checked at all nonnegative pairwise crossings, one point between consecutive crossings and one tail point. The rational check is separate from the formal specialization proved below.

### Counterexample with fixed import and debt holdings

The numerical specialization in the licence-share sensitivity check is now proved in Lean. Hold the oil market and debtor of Ex fixed. Thus d=41/2, A=53/2, θ=1/2, X=4, τ=1 and the debt share α=13/64 gives L=13/4. The current default cost gap is δ=30. Repayment is weakly best at fiscal income H precisely for H≤27, and default is weakly best for H≥27. This follows directly from Lin.best_iff and nonnegative fiscal receipts. Damage is the identity.

At full licence retention, cash is strictly increasing and reaches 27 at b=2. When μ=19/180, its derivative k+2hx is still positive on [0,4] and it reaches 27 at b=5/2. Each specification therefore has a last repayment point and strict free default with J=43. The same competitive market and debt holdings apply in both cases.

At μ=1 the fixed-share test gives U−L=29/108>0, Q(z)=25/16<L and δ<J. Under each rule D-only occurs before R-only. At μ=19/180 the same test gives U−L=−1/432<0. The necessary inequality fails under each rule. Thus changing only the treasury's share of auction receipts can eliminate a reversal when θ and α are fixed, even though the existence of *some* pair θ and α supporting reversal is independent of μ. This result concerns observations at two increasing weights. It requires no assertion that exact optima exist at all other weights.

The declarations in QR02PermitExample are QR02.Oil.Ex.Licence.cut_at, full_cut, reduced_cut, high, low, changes_with_retention and fixed_counterexample. The final theorem is stated with the physical shareOnly predicate and the debtor's discounted claim formula. It uses the regularity, equilibrium, fiscal accounting and four-candidate reductions of the preceding modules.

### Exceptional disagreement in actual outcomes

Assume the same cut and identity damage as in the fixed-share test, and put $a=S(b)$ and $B=H(b)$. For *all* retained shares the condition for T to add a D-only to R-only reversal absent under O reduces to

$$
\delta=B,\qquad L=a.
$$

If $\delta =B$ the tail of $Q$ is the constant $a$. Since $B<J$ the middle piece strictly decreases from $u$ to $z$, so $U\ge Q(u)>a$. This eliminates the other inequalities in the general exceptional test. Every such case has optimizers at all weights. This is SCut.gain_simple_iff using Lines.exceptional_gap.

Suppose now that both rules have optimizers for every nonnegative weight. Their *label correspondences* differ somewhere iff the same two equalities hold. The R condition is identical. D differs only if $t>z$ and $Q(t)\ge L$. Total existence forces $\delta \le B$ and $Q(z)\le L$. Since $Q(t)-Q(z)=(t-z)(\delta -B)$ on the tail, equality throughout is necessary. Conversely take $t=z+1$ to witness the difference. In fact for every $t>z$ the exceptional case has both labels under O and R alone under T. At $z$ both rules have both labels. For earlier weights the classification follows from $Q$. This is SCut.total_disagreement. Even where the labels agree there can be a difference in optimal *policies*. At $z$ when $Q(z)=L$, O admits the boundary D as well as free D, while T excludes the former.

### Scope of completion

Results for the specified competitive family include all shares, all admissible weights and the stated debtor and damage classes. The sharp bounds rely on the derived shapes. The same hypotheses do not follow from merely having producers and domestic consumers. One possible extension is to derive the requisite shape restrictions for price, fiscal receipts and optimized surplus from a broader technology. Without it no universal three-switch claim follows. No empirical parameter fitting, strategic quota evasion, distorted taxes, endogenous duration or general refinancing process is part of these claims.

## 8. Formal statement and assumption map

Each file is identified by its name without the .lean extension in the repository root. Names are unqualified where the module and enclosing namespace are unambiguous. QR01.World and QR01.Game are the original primitive and reduced structures. QR02.Oil is the new physical market. The frozen declarations, including implicit parameters, govern all statements. The [theorem index](checks/results.tsv) gives fully qualified names for 28 groups of results.

| Object or quantifier | Formal source | Meaning and exclusions |
|---|---|---|
| Current floor, future inputs, feasible default, utility shape | QR01Game, Debtor.Regular, Best, best_strict | Choice only among feasible options. Strict single crossing applies when current costs differ. |
| Physical caps, prices and regularity | QR01World, QR01Primitive, QR01Controls, QR01Main | The game inherits nonnegative revenue and continuous optimized surplus. Arbitrary monotone surplus alone would not imply the primitive zero-purchase restriction. |
| O and T, exact attainment, at least vs exactly | QR02Spec, QR02World, QR02CellsSharp | Game.statesT, admT_single, World.outT_iff, changesT_iff, Exactly, Cells.physical. |
| Empty branches and four states | QR02Exist, QR02ExistShape | outT_top_iff includes empty-set guards. fourT_iff uses nonempty branches and continuous damage. existsT_zero covers arbitrary monotone damage. |
| Missing weights and jumps | QR02ExistJump, QR02IslandsCount, QR02IslandsSharp, QR02IslandsLeft | World.no_optT_plot, no_opt_left, countable_intervals, components_countable, shapes_left. Missing is restricted to nonnegative weights. |
| Sharpness of failure regions | QR02ExistExamples, QR02ExistClosed, QR02ExistCounter, QR02IslandsInfinite | Both directions for two regressions and the two closed-left families. Interlace gives subintervals of infinitely many components. |
| Upper bounds and persistence | QR02SwitchBase, QR02SwitchFree, QR02Front, QR02Persist, QR02SwitchZero | World.priority_bounds and zero_claims derive restrictions on every regular world. No existence premise is imposed between sampled observations. |
| Attainment and boundary behavior | QR02Regression, QR02Ties, QR02SwitchWeak, QR02SwitchActive, QR02SwitchNoDebt | Includes working worlds at free indifference, positive and zero debt receipts, ties on a ray and loss of the tangent R quantity. |
| Every finite n and all weights in one market | QR01Wave, QR01Endless, QR02Endless, QR02Main | endless_all_eta, endless_sharp, unbounded_total. The positive perturbation theorem in QR02SwitchTransfer is a separate finite-word statement. |
| Directional and refined bounds | QR01Four, QR01Rising, QR01Falling, QR02SwitchSlope, QR02SwitchSharp, QR02ExistMirror | Strict free D, positive cost gap, indicated shape. MirrorLow is a stronger auxiliary test requiring care at equality. |
| All admissible divisions | QR01Split, QR01Guarantee, QR02Guarantee, QR02Bridge | guaranteed_priority_iff, front and back specializations, share_threshold. Positive debt value, single demand, continuous strictly increasing damage. |
| Each cap, all trades, ownership, transfers | QR02Oil, QR02OilPermit, QR02OilAccounts, QR02OilFiscal, QR02OilShares | equilibrium_iff, equilibrium_unique, permit_iff, income_total, income_alloc, projection_iff. The licence price at zero is an exception to price uniqueness. |
| Fiscal allocation to the two rules | QR02Physical, QR02OilSlope, QR02Comprehensive, QR02Finer | policy_iff, share_out_iff, shared_cover, all_shares_three, shares_finer. Public shares vary independently on the closed unit square. |
| Attainment of the four bounds | QR02OilPriority, QR02Cells, QR02CellsWords, QR02CellsSharp | Ex.physical_sharp and Cells.all_four. Cells.Sharp requires all nonnegative weights with identical physical optimizers. |
| Cutoff existence, exact policy tests | QR02Endpoints, QR02Formula, QR02Partial | make_cut, make_scut, SCut.formulas, missing_formula, all_shares_linear_two. Fixed cut is constructed, including the zero-quantity case. |
| Proportional divisions and fixed pairs | QR02Proportional, QR02Ownership, QR02FixedLines, QR02Fixed, QR02AllOwnership, QR02AllOwnershipFixed | Positive debt value for the variable-share test. The fixed-pair test allows zero receipts. |
| Exceptional reversal and licence sensitivity | QR02FixedExample, QR02FixedSimple, QR02Rule, QR02PermitExample | Gain.exact_gain, SCut.gain_simple_iff, total_disagreement and Ex.Licence.fixed_counterexample. Under total existence labels and policies must still be distinguished. |

### Reproducible boundary of the formal claim

QR02Main imports every branch, with no hypothesis representing an unproved bridge. QR02Audit audits the full imported project environment, including internal declarations. Its own commands add no theorem. The repository includes the proof sources, the [name list](checks/theorems.txt) and [verification driver](checks/verify.py). The exact rational checks illustrate particular examples. They do not certify the real-variable quantifiers on their own. Neither novelty nor empirical fit follows from the formal results.
