import VerifiedTalmud.Catalog

namespace Talmud.NearAndFar
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 3:8:4.
MODELING: Test Hanina’s distinction between forbearance and waiver. Model his response by full eventual collection and absence of immediate collection. No chronology inferred for individual events. -/

def delayed (immediate : Prop) (late : Prop) := ¬immediate ∧ late

def settlement (immediate : Prop) (late : Prop) (collected : Prop) (waived : Prop) := (collected ↔ immediate ∨ late) ∧ (waived → ¬collected)

theorem deferredCollection (immediate : Prop) (late : Prop) (collected : Prop) (waived : Prop) : delayed immediate late → settlement immediate late collected waived → ¬(¬immediate → waived) := by
  unfold delayed settlement at *
  grind

theorem missingPremise (immediate : Prop) (late : Prop) (collected : Prop) (waived : Prop) : ¬immediate → settlement immediate late collected waived → (¬immediate → waived) → ¬late := by
  unfold settlement at *
  grind

end Talmud.NearAndFar
