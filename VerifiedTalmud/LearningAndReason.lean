import VerifiedTalmud.Catalog

namespace Talmud.LearningAndReason
open Catalog

/- SOURCE: Shabbat 63a:14–15.
MODELING: Use Kahana’s recollection of completing study by eighteen without yet grasping the cited principle. Age and understanding are observation times in a common order, not a claim about the exact later year. -/

def history (study : Nat) (age : Nat) (understanding : Nat) := study≤age ∧ age=18 ∧ age<understanding

def orderCase (study : Nat) (understanding : Nat) := study<understanding

theorem orderingConsequence (study : Nat) (age : Nat) (understanding : Nat) : history study age understanding → orderCase study understanding ∧ ¬(study≤age → understanding≤age) := by
  unfold history orderCase at *
  grind

theorem noBoundOnDelay (study : Nat) (delay : Nat) : study≤18 → delay>0 → history study 18 (18+delay) := by
  unfold history at *
  grind

end Talmud.LearningAndReason
