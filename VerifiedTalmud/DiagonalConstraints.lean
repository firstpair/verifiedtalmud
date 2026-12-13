import VerifiedTalmud.Catalog

namespace Talmud.DiagonalConstraints
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:6:5.
MODELING: Compare the ten-unit beam condition and the four-unit wall extension attributed to Lakish. Keep the measurements separate and compare only the stated ceilings. -/

def lengthTest (beam : Nat) := beam≤10

def wallTest (p : Person) (offset : Nat) := p=«rabbi-shimon-b-lakish» ∧ offset≤4

theorem whichConditionBinds (beam : Nat) (offset : Nat) : lengthTest beam → (¬(lengthTest beam ∧ wallTest «rabbi-shimon-b-lakish» offset) ↔ offset>4) := by
  unfold lengthTest wallTest at *
  grind

theorem equalExtensionAllowance (beam : Nat) (offset n : Nat) : lengthTest beam → wallTest «rabbi-shimon-b-lakish» offset → (lengthTest (beam+n) ∧ wallTest «rabbi-shimon-b-lakish» (offset+n) ↔ n≤min (10-beam) (4-offset)) := by
  unfold lengthTest wallTest at *
  grind

end Talmud.DiagonalConstraints
