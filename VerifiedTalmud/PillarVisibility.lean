import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 4b:4-5. Abaye proposes projecting the isolated pillar’s walls upward. Rava requires recognizable partitions.
MODEL: Test a fixed ten-handbreadth pillar of adequate area, in a structure above twenty cubits. Assume six handbreadths per cubit and model the height limit as inclusive.
-/
namespace Talmud.PillarVisibility
open Catalog

def passes (v : Person) (roof : Nat) :=
  roof > 120 ∧ roof - 10 ≤ 120 ∧ v = «abaye»

theorem interval (h : Nat) :
    passes «abaye» h ∧ ¬ passes «rava» h ↔ 121≤h ∧ h≤130 := by
  simp [passes,«abaye»,«rava»] <;> omega

theorem shift (h : Nat) (k : passes «abaye» h) :
    ¬passes «abaye» (h+10) ∧ ¬passes «abaye» (h-10) := by
  unfold passes at *; omega

end Talmud.PillarVisibility
