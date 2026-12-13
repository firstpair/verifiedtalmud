import VerifiedTalmud.Catalog

namespace Talmud.SandalInference
open Catalog

/- SOURCE: Sotah 40a:15.
MODELING: Compare two sufficient explanations for the same ordinance, including Ashi's concern about a broken strap and resulting suspicion. Do not require either motive exclusively. -/

def sages (respect : Prop) (prohibition : Prop) := respect → prohibition

def alternative (p : Person) (strapRisk : Prop) (prohibition : Prop) := p=«rav-ashi» ∧ (strapRisk → prohibition)

theorem alternativeExplanation (respect : Prop) (strapRisk : Prop) (prohibition : Prop) : strapRisk → alternative «rav-ashi» strapRisk prohibition → sages respect prohibition ∧ sages False prohibition := by
  unfold sages alternative at *
  grind

theorem failureCondition (respect : Prop) (strapRisk : Prop) (prohibition : Prop) : ¬prohibition → (sages respect prohibition ∧ alternative «rav-ashi» strapRisk prohibition ↔ ¬respect ∧ ¬strapRisk) := by
  unfold sages alternative at *
  grind

end Talmud.SandalInference
