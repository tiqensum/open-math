import UTZT

-- Fail if the theorem disappears or if the reported axiom list changes.
/-- info: 'UTZT.B.maximalCP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UTZT.B.maximalCP
