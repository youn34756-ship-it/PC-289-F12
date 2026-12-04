# PC-597 work log

2026-12-04. AI-assisted mathematical investigation, Lean formalization and independent GitHub Actions verification. This log summarizes the actual work and links the Git history and verifier logs; it is not a fabricated contemporaneous transcript.

## Research and construction

Read the supplied official PC-000597 task and formal statement, and inspected its comparator configuration. Searched the public Physics Commons issues for PC-597 and PC-000597 and selected GitHub repository queries. No separate solution was located in those searches. This does not establish absolute priority.

The counterexample uses a fixed-number paired spatial trial state with a finite family of localized orbitals. The exchange/pair coefficient has negative sign; the sum of the localized Coulomb matrix elements grows with the subdivision scale. The gradient energy per particle approaches a finite condensate value at fixed subdivision. Select finite subdivision and particle count, then independently sample finite nuclear positions from the condensate density; the mean point-nucleus energy differs from the background energy by a nonpositive self-energy correction. Equal positive real charges N/M satisfy both charge restrictions for sufficiently large finite M. The spin lift has q=N and exactly the required antisymmetry; A=0. See PROOF.md and AUDIT.md.

## Formalization and verification

- Earlier successful full builds include [run 47328746733](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47328746733) and [run 47334425517](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47334425517), with 94/190 and 185/362 explicit/audited declarations respectively.
- [Run 47337769288](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337769288) found three remaining elaboration errors in the final assembly. They were repaired in commit 1c830cc7bb173aecaaee298b634547a5bc6825a5.
- [Run 47337993655](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655) passed the full build, separate Lean execution and allowlist audit (502 declarations; 244 explicit dependency checks). Both final theorems depend exclusively on propext, Classical.choice and Quot.sound. No sorryAx.
- The standalone negative submission was assembled mechanically from the two source files at this verified proof commit. It contains the unchanged official definitions, the exact affirmative proposition as a definition, and the unconditional theorem of its negation. The standalone file is separately included in the independent Lean project build.
- The official comparator is configured to require the affirmative theorem spin_multiplicity_independent_stability. It cannot accept a proof of its negation under that signature. No official checker verdict or L3/L4 level is claimed. See check_output.txt for the independent verification evidence and LEAN_STATUS.md for scope.

## Selected recorded commits (newest first)

- [fa0e6a39e2d5](https://github.com/youn34756-ship-it/PC-289-F12/commit/fa0e6a39e2d59864230be3f3fbc9fee7fd596e9c): PC-597 Lean stage 1: lean-toolchain
- [ba7458bb5b4a](https://github.com/youn34756-ship-it/PC-289-F12/commit/ba7458bb5b4a42672b813822095036907d71a276): PC-597 Lean stage 1: lakefile.toml
- [f78ecca71e74](https://github.com/youn34756-ship-it/PC-289-F12/commit/f78ecca71e745237ca497dfc05b8d5609faaf69e): PC-597 Lean stage 1: README.md
- [5ac5fab51654](https://github.com/youn34756-ship-it/PC-289-F12/commit/5ac5fab51654e02e3ac3d540fffd4b03ae964cbd): PC-597 Lean stage 1: OfficialDefinitions.lean
- [8297b8d075ed](https://github.com/youn34756-ship-it/PC-289-F12/commit/8297b8d075ed030b56cf9761ac683c6bb0009806): PC-597 Lean stage 1: CounterexampleCore.lean
- [2316d8408cd2](https://github.com/youn34756-ship-it/PC-289-F12/commit/2316d8408cd2fa0b6005bf7c1002a06a51a92eb6): PC-597: target the forbidden ket coefficient explicitly
- [2a95c6ca89f0](https://github.com/youn34756-ship-it/PC-289-F12/commit/2a95c6ca89f0fdc300f5c932160807195dc55e2c): PC-597: specify orbital overlap integrand type explicitly
- [fe27b7e57ee1](https://github.com/youn34756-ship-it/PC-289-F12/commit/fe27b7e57ee16edd9e0c7780a891e9e27338f3b7): PC-597: synchronize AUDIT.md with verified unconditional refutation
- [19a5da5e092b](https://github.com/youn34756-ship-it/PC-289-F12/commit/19a5da5e092b10875da420d383df083eaad8e7ec): PC-597: synchronize PROOF.md with verified unconditional refutation
- [8ef65b803a0d](https://github.com/youn34756-ship-it/PC-289-F12/commit/8ef65b803a0d72c158101418d5386748cd32f634): PC-597: synchronize README.md with verified unconditional refutation
- [c943226538d8](https://github.com/youn34756-ship-it/PC-289-F12/commit/c943226538d8d12e069f5caed4c4ccec874a5781): PC-597: make background orbital integral rewrite explicitly quantified
- [a67497992eb2](https://github.com/youn34756-ship-it/PC-289-F12/commit/a67497992eb27e1280801af0a20f18782424be01): PC-597: unfold composition in scalar Coulomb limit proof
- [5dbd333e7bbf](https://github.com/youn34756-ship-it/PC-289-F12/commit/5dbd333e7bbf962cfbbdaf6af4af2621cc7f8669): PC-597: fix measurable permutation evaluation and integrable composition
- [3d2f3c6e0d22](https://github.com/youn34756-ship-it/PC-289-F12/commit/3d2f3c6e0d22bb73f72df8740740d39243509d24): PC-597 CI: audit the actual Lean module root
- [9d81187dfdd0](https://github.com/youn34756-ship-it/PC-289-F12/commit/9d81187dfdd0ef006a8576a57415091ee2629756): PC-597: formalize fermionic spin lift and density factorization
- [ac0d711c9ef2](https://github.com/youn34756-ship-it/PC-289-F12/commit/ac0d711c9ef2b88bb2b9e75fd60aa69c0829cbfb): PC-597: package verified negative proof as standalone Solution.lean
- [2454380d00ce](https://github.com/youn34756-ship-it/PC-289-F12/commit/2454380d00ce91360a15cce51138d29b0afbb77e): PC-597: synchronize lean/README.md with verified unconditional refutation
- [cab264b57f8c](https://github.com/youn34756-ship-it/PC-289-F12/commit/cab264b57f8c98a7fe5a09f366453f2d2b5f1d80): PC-597: document verified unconditional refutation and successful axiom audit
- [50a2887227fd](https://github.com/youn34756-ship-it/PC-289-F12/commit/50a2887227fdc2d938f5f7657342ce2caddd578b): PC-597: document verified unconditional refutation and successful axiom audit
- [af64041e28d1](https://github.com/youn34756-ship-it/PC-289-F12/commit/af64041e28d122239cac8512769e456e1dae3a82): PC-597: repair point-nucleus integrability and scalar identification elaboration
- [f200d576dccf](https://github.com/youn34756-ship-it/PC-289-F12/commit/f200d576dccf2f67b6ab8c1107410b419c0f5c36): PC-597: repair remaining support elaboration and sampling integration conversions
- [9a439c958e38](https://github.com/youn34756-ship-it/PC-289-F12/commit/9a439c958e3890d5c9ab6481e1a51a5b4b97c9dc): PC-597: correct density-product namespace and compact-support syntax
- [1c830cc7bb17](https://github.com/youn34756-ship-it/PC-289-F12/commit/1c830cc7bb173aecaaee298b634547a5bc6825a5): PC-597: align final average, spin-weighted integral and kinetic bound
- [e8808793d749](https://github.com/youn34756-ship-it/PC-289-F12/commit/e8808793d7490c909dbc4012644263f627c99e46): PC-597: assemble the full negation of the official stability proposition
- [afb9e4bc7679](https://github.com/youn34756-ship-it/PC-289-F12/commit/afb9e4bc76795c5a6dfbc4c530f5269811742fdb): PC-597: close remaining derivative support and Coulomb bilinear conversion errors
- [ba3066a0da78](https://github.com/youn34756-ship-it/PC-289-F12/commit/ba3066a0da78e9776f6c46bfd1fbda0364f9e06b): PC-597: repair compact-square integrability, bump normalization and bilinear identities
- [c97e330add22](https://github.com/youn34756-ship-it/PC-289-F12/commit/c97e330add2233a4d35b48c50c7f24b7e3337a5a): PC-597: explicitly rewrite the swapped particle coordinate in derivative invariance
- [5caff77e9da2](https://github.com/youn34756-ship-it/PC-289-F12/commit/5caff77e9da21992d473bf12f8b4cebf2639c137): PC-597: close remaining two coefficient proofs by rewriting successor powers
- [047ee96be9bd](https://github.com/youn34756-ship-it/PC-289-F12/commit/047ee96be9bd312e08449e21eefd3bfe9a50e946): PC-597: fix permutation sign projection and finite spin sum elaboration
- [d2a7e0723663](https://github.com/youn34756-ship-it/PC-289-F12/commit/d2a7e0723663ab22b58bed15decb1738a464b819): PC-597: formalize actual atomless nuclear sampling density and its Coulomb averages
- [f3ac4f383575](https://github.com/youn34756-ship-it/PC-289-F12/commit/f3ac4f3835754d66a8b8a90dd0cae5fc54c1f60c): PC-597: derive exact spatial gradient energy and condensate per-particle limit
- [0a066360d6e9](https://github.com/youn34756-ship-it/PC-289-F12/commit/0a066360d6e9539036f24cbaa91fe20c10a74064): PC-597: resolve definitional aliases in exact one-body and Fubini reductions
- [68169c4d20e4](https://github.com/youn34756-ship-it/PC-289-F12/commit/68169c4d20e413c5617010e5a5203d4dea86b151): PC-597: connect complete scalar limit to actual continuous-background Coulomb energy
- [869ca7236f3e](https://github.com/youn34756-ship-it/PC-289-F12/commit/869ca7236f3e86d20e7df93656da49a194e33d65): PC-597: fix explicit local-integrability lemma application and finite-sum scaling
- [0701a3a4080a](https://github.com/youn34756-ship-it/PC-289-F12/commit/0701a3a4080a955e70e9b18e50c9757065be85c5): PC-597: remove redundant tactics and close proof-irrelevant excited-sector equality

- [Run 47339156395](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47339156395): standalone Solution.lean built successfully (9051 jobs); final theorem uses only the three permitted standard axioms. The repository was packaged into a dedicated root-layout submission branch without changing the verified Lean source.
