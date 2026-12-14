import VerifiedTalmud.Catalog

namespace Talmud.PanelExpansionInterpretation
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 5:5:1.
MODELING: Start with the stated panel of twenty-three, enlarging by pairs up to seventy-one. Model the final tally of thirty-five favoring acquittal with shifts only in their favor. -/

def size (initial : Nat) (rounds : Nat) (panel : Nat) := initial=23 ∧ panel=initial+2*rounds ∧ panel≤71

def majority (shifts : Nat) := 35+shifts>36-shifts

theorem exactExpansion (initial : Nat) (rounds : Nat) (panel : Nat) : size initial rounds panel → rounds≤24 ∧ (panel=71 ↔ rounds=24) := by
  unfold size at *
  grind

theorem finalShift (shifts : Nat) : (majority shifts ↔ shifts≥1) ∧ (35+1=36 ∧ 36-1=35) := by
  unfold majority at *
  grind

end Talmud.PanelExpansionInterpretation
