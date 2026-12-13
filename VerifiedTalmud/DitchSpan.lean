import VerifiedTalmud.Catalog

namespace Talmud.DitchSpan
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 5:3:2.
MODELING: Compare the two-row dispute over separating the working space with the one-row three-vine exception. Rows are symmetric. Workspace means clearance beyond the vines themselves. -/

def sages (rows : Nat) (vines : Nat) (ditch : Prop) (workspace : Prop) := (rows=1 ∧ vines≥3) ∨ (rows=2 ∧ ditch ∧ workspace)

def other (rows : Nat) (vines : Nat) (ditch : Prop) := (rows=1 ∧ vines≥3) ∨ (rows=2 ∧ ditch)

theorem contestedCase (rows : Nat) (vines : Nat) (ditch : Prop) (workspace : Prop) : other rows vines ditch ∧ ¬sages rows vines ditch workspace ↔ rows=2 ∧ ditch ∧ ¬workspace := by
  unfold sages other at *
  grind

theorem thresholdShift (rows : Nat) (vines : Nat) (ditch : Prop) (workspace : Prop) : rows=1 → (¬sages rows vines ditch workspace ∧ ¬other rows vines ditch ∧ sages rows (vines+1) ditch workspace ∧ other rows (vines+1) ditch ↔ vines=2) := by
  unfold sages other at *
  grind

end Talmud.DitchSpan
