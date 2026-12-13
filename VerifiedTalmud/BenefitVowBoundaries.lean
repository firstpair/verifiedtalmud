import VerifiedTalmud.Catalog

namespace Talmud.BenefitVowBoundaries
open Catalog

/- SOURCE: Nedarim 38b:8.
MODELING: Combine only the two stated limits of the vow, on sitting during a visit and on treatment of property rather than the person. Independent acts are not ruled on here. -/

def visit (visits : Prop) (sits : Prop) := visits → ¬sits

def care (treats : Prop) (propertyCare : Prop) := treats → ¬propertyCare

theorem combinedVisit (visits : Prop) (sits : Prop) (treats : Prop) (propertyCare : Prop) : visits → treats → (visit visits sits ∧ care treats propertyCare ↔ ¬sits ∧ ¬propertyCare) := by
  unfold visit care at *
  grind

theorem independentRestrictions (visits : Prop) (sits : Prop) : visits → ¬sits → visit visits sits ∧ care True False ∧ ¬care True True := by
  unfold visit care at *
  grind

end Talmud.BenefitVowBoundaries
