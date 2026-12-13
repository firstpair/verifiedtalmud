import VerifiedTalmud.Catalog

namespace Talmud.TwoSensesOfGreat
open Catalog

/- SOURCE: Bava Kamma 86a:19.
MODELING: Compare the two proposed readings of the baraita offered in defense of Meir. Great refers either to means or age. -/

def means (rich : Prop) (great : Prop) := great ↔ rich

def age (p : Person) (adult : Prop) (great : Prop) := p=«rabbi-meir» ∧ (great ↔ adult)

theorem whenEvidenceDecides (rich : Prop) (adult : Prop) (great : Prop) : ¬(rich ↔ adult) → (means rich great ↔ ¬age «rabbi-meir» adult great) := by
  unfold means age at *
  grind

theorem acrossEconomicPositions (rich : Prop) (adult : Prop) (great : Prop) : age «rabbi-meir» adult great → ∀ b : Prop, age «rabbi-meir» adult b → (great ↔ b) ∧ ¬(means rich great ↔ means (¬rich) b) := by
  unfold means age at *
  grind

end Talmud.TwoSensesOfGreat
