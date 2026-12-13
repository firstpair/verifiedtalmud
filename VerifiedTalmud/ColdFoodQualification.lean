import VerifiedTalmud.Catalog

namespace Talmud.ColdFoodQualification
open Catalog

/- SOURCE: Avodah Zarah 76b:2.
MODELING: Track only the logical scope of a dietary permission. Rav Huna son of Rav Yehoshua's qualification limits the reported permission to cold food after the stated conditions. Failure of this route does not establish a general prohibition. -/

def general (meetsConditions : Prop) (covered : Prop) := covered ↔ meetsConditions

def limited (p : Person) (meetsConditions : Prop) (cold : Prop) (covered : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (covered ↔ meetsConditions ∧ cold)

theorem scopeDifference (meetsConditions : Prop) (cold : Prop) (covered : Prop) : limited «rav-huna-b-r-yehoshua» meetsConditions cold covered → (¬general meetsConditions covered ↔ meetsConditions ∧ ¬cold) := by
  unfold general limited at *
  grind

theorem negativeEvidence (meetsConditions : Prop) (cold : Prop) (covered : Prop) : limited «rav-huna-b-r-yehoshua» meetsConditions cold covered → ¬covered → (cold → ¬meetsConditions) ∧ (meetsConditions → ¬cold) := by
  unfold limited at *
  grind

end Talmud.ColdFoodQualification
