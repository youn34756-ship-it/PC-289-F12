# Lean verification status — PC-000597

2026-12-04. The complete candidate refutation has been written; final verification is pending as of this record.

## Verified baseline and subsequent checks

- Lean 4.35.0; Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.
- [Successful full build, run 47334425517](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47334425517): 185 explicit dependency checks and 362 audited declarations, all restricted to propext, Classical.choice and Quot.sound.
- [Later build, run 47337769288](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337769288), commit af64041e28d122239cac8512769e456e1dae3a82: every auxiliary declaration elaborated without reported errors; three errors remained in the final assembly theorem. In particular the continuous-background negative-energy construction and the actual spin-weighted kinetic and point-nucleus energy identifications were checked. This run did not pass the whole-file build.
- [Final assembly revision, run 47337993655](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655), commit 1c830cc7bb173aecaaee298b634547a5bc6825a5: repairs the three errors reported in the preceding run. The result must be checked before claiming an unconditional machine-verified refutation.

## Exact target

```lean
theorem pc597_refutation : ¬ StabilityClaim :=
  PC000597.refute_of_uniform_discrete_collapse PC000597.uniform_discrete_collapse
```

The proposition and energy definitions in OfficialDefinitions.lean are unchanged from the supplied affirmative challenge. CounterexampleCore.lean includes a proof of the former premise UniformDiscreteCollapse and explicit print-axioms checks for both final declarations. The geometric construction uses two separated positive bumps to establish the positive Coulomb energy of a zero-integral orbital, and a cubic grid of disjoint scaled copies. The verified coarse kinetic upper bound suffices for the same instability argument. 

The official supplied checker tests the affirmative proposition, so a separate negative-target checker or organizer review is necessary. No official acceptance, verification level, or independent expert review is claimed.
