# A counterexample to spin-multiplicity-independent relativistic Coulomb stability (PC-597)

Working proof, 2026-12-04. Mathematical argument; the exact negative proposition has since passed independent Lean verification ([CI log](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655), [verification record](LEAN_STATUS.md)). Independent peer review remains pending. The formal proof uses a coarse linear kinetic bound instead of the sharp bound below, a separated-bump construction for the zero-mean orbital, and an unnormalized spin lift with a positive common factor.

## Theorem

For every alpha > 0 and every c > 0, there exist positive integers N, M and q=N, pairwise distinct nuclear positions R_a in R^3, equal positive nuclear charges Z=N/M, and a normalized smooth compactly supported antisymmetric wave function Psi such that

$$\alpha Z\le 2/\pi,\qquad q\alpha(\pi\alpha Z/2)^2<c,$$

but, with A=0,

$$\left\langle\Psi,\left(\sum_{i=1}^N |p_i|+\alpha V_C\right)\Psi\right\rangle<0.$$

In particular the existential stability statement of PC-597 is false: for any proposed positive c_0,c_1 take alpha=c_0/2 and c=c_1. The proof below uses finite-mode, fixed-particle-number trial states, not the thermodynamic limit of jellium.

## 1. Orbitals and a divergent Coulomb sum

For real compactly supported smooth functions define

$$D(f,g)=\iint_{\mathbb R^3\times\mathbb R^3}\frac{f(x)g(y)}{|x-y|}\,dx\,dy.$$

Choose a real, normalized u in C_c^infty(R^3), equal to a positive constant b on the unit cube Q=[0,1]^3. Choose a nonzero real v in C_c^infty((0,1)^3) with integral zero and L^2 norm one. For example normalize -Delta g for a nonzero real g in C_c^infty((0,1)^3). Then D(v,v)>0, since for that choice the Newton potential identity gives D(-Delta g,-Delta g)=4 pi int |grad g|^2.

Partition Q into K=L^3 cubes of side 1/L for an integer L>=1. If r_j is the lower corner of cube j, put

$$v_j(x)=L^{3/2}v(L(x-r_j)),\qquad j=1,\ldots,K.$$

The orbitals u,v_1,...,v_K are real and orthonormal. Indeed the v_j have disjoint supports and unit norm, and <u,v_j>=b int v_j=0. Set u_0=u and u_j=v_j for j>=1. Define

$$D_{ij}=D(u_i^2,u_j^2),\qquad X_j=D(u v_j,u v_j).$$

On the support of v_j, u=b. A change of variables gives

$$X_j=b^2 L^{-2}D(v,v),\qquad\sum_{j=1}^K X_j=b^2 L D(v,v).\tag{1}$$

Thus the sum can be made arbitrarily large by choosing L. All quantities are finite for each fixed L.

## 2. A normalized, number-conserving paired trial state

Fix L for the moment and let N>=2K. For S a subset of {1,...,K}, let |S;N> be the normalized symmetrized tensor product with N-2|S| particles in u, two particles in each v_j for j in S, and no particles in the other orbitals. Different S give orthogonal vectors. For a fixed real parameter a=1/2, define

$$\Phi_N=(1+a^2)^{-K/2}\sum_{S\subset\{1,\ldots,K\}}(-a)^{|S|}|S;N\rangle.\tag{2}$$

This is a normalized symmetric member of C_c^infty(R^{3N}). The expansion has only even occupations in each excited mode. Write n_j for the occupation numbers and m=sum_{j>=1} n_j; then n_0=N-m and 0<=m<=2K. Under the squared coefficients of (2), the indicators 1_{j in S} are independent Bernoulli variables of probability a^2/(1+a^2), so

$$\langle n_j\rangle=\frac{2a^2}{1+a^2}\quad(j\ge1).\tag{3}$$

For fixed K, all expressions below are evaluated at finite N; the limit N->infinity is only a way to choose a sufficiently large finite N.

## 3. Kinetic energy bound

Let T_j=||grad u_j||_2^2. For any one-body operator with finite matrix elements on the chosen orbitals, its sum over particles is represented by sum_{r,s}<u_r,Bu_s> a_r^dagger a_s. All off-diagonal one-body expectations vanish, since moving one particle between two distinct modes changes the parity of at least one excited mode. Consequently

$$\frac1N\sum_{i=1}^N\|\nabla_i\Phi_N\|_2^2=\frac{\langle n_0\rangle T_0+\sum_{j=1}^K\langle n_j\rangle T_j}{N}\longrightarrow T_0.\tag{4}$$

By the Fourier transform and Cauchy-Schwarz on each normalized state, followed by Cauchy-Schwarz for the finite sum,

$$\frac1N\sum_i\langle\Phi_N,|p_i|\Phi_N\rangle\le\left(\frac1N\sum_i\|\nabla_i\Phi_N\|_2^2\right)^{1/2}.\tag{5}$$

In particular its limsup is at most ||grad u||_2, independent of L.

## 4. Continuous background: the exact leading Coulomb term

Introduce the positive continuous background B_N(x)=N u(x)^2, of total charge N. Let

$$V_B=\sum_{i<j}|x_i-x_j|^{-1}-\sum_i\int\frac{B_N(y)}{|x_i-y|}\,dy+\frac12D(B_N,B_N).$$

The following calculation takes place entirely in the finite span of the orbitals above. With standard bosonic creation and annihilation operators a_j^dagger,a_j, the two-body repulsion restricted as a quadratic form to this span is

$$\frac12\sum_{r,s,t,w=0}^K D(u_r u_t,u_s u_w)\,a_r^\dagger a_s^\dagger a_w a_t.\tag{6}$$

This follows by expanding the two-body matrix elements in the orthonormal orbital basis and counting the two orderings of each unordered particle pair. The creation/annihilation formulas on normalized occupation vectors are a_j|n>=sqrt(n_j)|n-e_j> and a_j^dagger|n>=sqrt(n_j+1)|n+e_j>. Thus (6) is also a finite combinatorial calculation, without a Fock-space limit.

The background one-body expectation is -N sum_j D_{0j}<n_j>, by the parity observation above. Its self-energy is N^2 D_{00}/2.

Terms of (6) with four zero indices, combined with the condensate-background term and the background self-energy, give

$$\frac{D_{00}}2\langle n_0(n_0-1)-2N n_0+N^2\rangle=\frac{D_{00}}2\langle m^2-n_0\rangle.\tag{7}$$

Dividing by N yields -D_{00}/2 in the limit.

Terms with exactly two zero indices can be nonzero only if the other two indices agree, say j>=1, by even-occupation parity. The four choices with one zero among the creation indices and one among the annihilation indices give (D_{0j}+X_j)<n_0 n_j>. The remaining two choices are the pair excitation and its adjoint, together contributing X_j Re <(a_j^dagger)^2 a_0^2>. Subtract the corresponding background term -N D_{0j}<n_j>. Since n_0=N-m and m is bounded by 2K, the combined direct term D_{0j}<(n_0-N)n_j> divided by N vanishes. The exchange contribution divided by N converges to X_j<n_j>.

For the pair term, (2) and the occupation-vector rules give exactly

$$\left\langle (a_j^\dagger)^2 a_0^2\right\rangle=\sum_{S:\,j\notin S}c_{S\cup\{j\}}c_S\sqrt{2(N-2|S|)(N-2|S|-1)},$$

where c_S=(-a)^|S|/(1+a^2)^{K/2}. For N>=2K and j not in S the square root is well-defined. For fixed K, division by N and taking the limit gives

$$\lim_{N\to\infty}\frac1N\left\langle (a_j^\dagger)^2 a_0^2\right\rangle=\sqrt2\sum_{S:\,j\notin S}c_{S\cup\{j\}}c_S=-\frac{\sqrt2 a}{1+a^2}.\tag{8}$$

Terms with one or three zero indices vanish: the sum of changes in the excited occupations is odd and so at least one excited occupation changes parity. Terms with no zero indices have uniformly bounded matrix elements as N varies, since each excited occupation is at most two on the support of (2), and there are finitely many terms for fixed K. Their contribution divided by N tends to zero. These exhaust the sum (6).

Combining (3), (7) and (8),

$$\lim_{N\to\infty}\frac{\langle\Phi_N,V_B\Phi_N\rangle}{N}=-\frac{D_{00}}2-\beta\sum_{j=1}^K X_j,\qquad \beta=\frac{\sqrt2 a-2a^2}{1+a^2}=\frac{2(\sqrt2-1)}5>0.\tag{9}$$

The crucial negative term is the pair excitation, not a Hartree product. Equation (1) makes the right hand side of (9) tend to -infinity as L increases.

## 5. Choose finite parameters and replace the background by point nuclei

Given alpha>0, choose L so large that

$$\|\nabla u\|_2-\alpha\left(\frac{D_{00}}2+\beta b^2 L D(v,v)\right)<0.$$

Fix this L and K=L^3 before varying N. By (4), (5), and (9), there is a finite N>=2K for which the normalized trial state has strictly negative energy with the continuous background:

$$E_B=\left\langle\Phi_N,\left(\sum_i|p_i|+\alpha V_B\right)\Phi_N\right\rangle<0.\tag{10}$$

In fact the same holds if the kinetic energy in (10) is replaced by the upper bound sqrt(N sum_i ||grad_i Phi_N||^2).

Now take any integer M>=1. Sample R_1,...,R_M independently from the probability density u^2 and set Z=N/M. The samples are pairwise distinct almost surely, since u^2 is absolutely continuous. The expectation of the electron-nucleus term equals its continuous-background counterpart, while independence gives

$$\mathbb E\sum_{a<b}\frac{Z^2}{|R_a-R_b|}=\binom M2\frac{N^2}{M^2}D_{00}=\frac{N^2}2\left(1-\frac1M\right)D_{00}.$$

The integrals are finite because the orbitals are smooth and compactly supported and the kernel 1/|x| is locally integrable in three dimensions. The expectation of the actual point-nucleus energy is therefore

$$\mathbb E E_R=E_B-\frac{\alpha N^2}{2M}D_{00}<0.\tag{11}$$

Thus for every M there exists a pairwise distinct finite nuclear configuration with E_R<0. No limit M->infinity is needed in the energy comparison. The same conclusion holds for the kinetic upper bound specified after (10).

Set q=N and choose the finite integer M strictly greater than

$$\max\left\{1,\frac{\pi\alpha N}{2},\frac{\pi\alpha^{3/2}N^{3/2}}{2\sqrt c}\right\}.$$

Then the positive charges Z=N/M meet both restrictions of the theorem, since

$$q\alpha(\pi\alpha Z/2)^2=\frac{\pi^2\alpha^3N^3}{4M^2}<c.$$

Select one of the distinct negative-energy configurations supplied by (11) for this M. All charges, particle numbers and nuclear positions are finite.

## 6. Fermionic embedding and domain

Take q=N and let chi(s_1,...,s_N)=(N!)^{-1/2} det[delta_{i,s_j}]_{i,j=1}^N, where s_j ranges from 1 to N. Its squared counting norm is one and it is totally antisymmetric. Define

$$\Psi(x_1,s_1;\ldots;x_N,s_N)=\Phi_N(x_1,\ldots,x_N)\chi(s_1,\ldots,s_N).$$

Then Psi is normalized, smooth and compactly supported in positions, and antisymmetric under simultaneous exchange of positions and spin labels. Spin-independent kinetic and Coulomb expectations equal those of Phi_N. The vector potential A=0 is locally square integrable. All Coulomb terms are integrable against the smooth compactly supported spin density, including the electron collision and electron-nucleus singularities. The finite kinetic energy follows from (5). Hence the trial state lies in the required form domain and gives the strictly negative expectation in the theorem. This proves the negation of the original stability conjecture. QED.

## 7. Direct check of the official variational kinetic definition

The uploaded Challenge.lean defines the kinetic form as the integral of an infimum over smooth compactly supported test functions. We can check its upper bound without appealing to a spectral-calculus identification. Let Q_i=sum_j ||partial_{x_{i,j}} Psi||_2^2 and ||Psi||_2=1. For t>0, use the admissible trial function

$$w_t=\frac{t^2}{t^2+Q_i}\Psi.$$

The quantity inside the infimum is then

$$\|\Psi-w_t\|_2^2+t^{-2}Q_i(w_t)=\frac{Q_i}{t^2+Q_i},$$

where Q_i(w_t) denotes the quadratic derivative form of w_t. If Q_i=0, simply use w_t=Psi. Integrating for Q_i>0 shows

$$\mathrm{magneticKineticEnergy}(0,i,\Psi)\le\frac2\pi\int_0^\infty\frac{Q_i}{t^2+Q_i}\,dt=\sqrt{Q_i}.$$

The bound is finite and its sum is at most sqrt(N sum_i Q_i). Sections 3--5 show negativity even with this latter upper bound. Therefore the construction addresses the mathematical content of the exact formal definition as well as the usual |p_i| operator. This section presents the sharp mathematical estimate. The successful Lean proof uses the coarser bound (2/pi)(squared norm + derivative form), which suffices for the same strict negativity.

## 8. Literature and scope

The mechanism uses number-conserving pair correlations from the usual Bogoliubov method, and the spin embedding and averaging of point nuclear locations have precedents in the original stability literature. The contribution here is their combination with the unbounded sum (1) and the arbitrarily fine positive nuclear charges to negate the specific universal statement. The proof does not assume the Foldy asymptotics, nor does it require a periodic Coulomb kernel, moving nuclei or an infinite particle system.

* E. H. Lieb and R. Seiringer, The Stability of Matter in Quantum Mechanics (Cambridge University Press, 2009), Chapter 8, especially pp. 159--162, conjecture after Theorem 8.2. DOI: https://doi.org/10.1017/CBO9780511819681.009 .
* E. H. Lieb and J. P. Solovej, Ground State Energy of the One-Component Charged Bose Gas, Commun. Math. Phys. 217 (2001), 127--163. https://arxiv.org/abs/cond-mat/0007425 .
* J. P. Solovej, Upper Bounds to the Ground State Energies of the One- and Two-Component Charged Bose Gases, Commun. Math. Phys. 266 (2006), 797--818. https://arxiv.org/abs/math-ph/0406014 . Theorem 1.1 supplies an alternative route to the result: use an arbitrarily negative nonrelativistic energy per particle, compare |p| <= alpha p^2/2+1/(2 alpha), and discretize the uniform background as in (11).
* Original public problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-000597 ; AIM 1039: https://github.com/MColbrook/AIM/blob/main/problems/1039-a-coupling-bound-independent-of-spin-multiplicity-for-relativistic-matter.md .

Searches on 2026-12-04 for PC-597 and PC-000597 in the official Physics Commons issues and selected public repository/web searches did not locate a separate solution. This is a bounded novelty check, not a guarantee of priority or proof that no earlier equivalent argument exists.

The official checker in the supplied package tests the affirmative declaration `spin_multiplicity_independent_stability` and compares its exact elaborated type. It cannot certify a negation with the same declaration name. A corrected negative target or expert review is necessary. The negative Lean theorem `pc597_refutation` has passed independent CI and the three-standard-axiom audit; this is not a verdict of the supplied affirmative-only checker. The argument uses arbitrarily small positive real nuclear charges and unbounded q; it does not refute known stability regimes at fixed q or for physical integer nuclear charges.
