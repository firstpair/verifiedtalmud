import VerifiedTalmud.Catalog

namespace Talmud.GranddaughterReading
open Catalog

/- SOURCE: Bava Batra 119b:11.
MODELING: Model only the reported grounds for the daughters’ silence. Jeremiah deletes the disputed word while Abaye reads it as a son’s daughter. No converse entitlement is assumed. -/

def shorter (p : Person) (son : Prop) (spoke : Prop) := p=«rabbi-yirmeyah» ∧ (son → ¬spoke)

def expanded (p : Person) (son : Prop) (granddaughter : Prop) (spoke : Prop) := p=abaye ∧ (son ∨ granddaughter → ¬spoke)

theorem extraRestriction (son : Prop) (granddaughter : Prop) (spoke : Prop) : shorter «rabbi-yirmeyah» son spoke ∧ ¬expanded abaye son granddaughter spoke ↔ spoke ∧ granddaughter ∧ ¬son := by
  unfold shorter expanded at *
  grind

theorem inheritanceInference (son : Prop) (granddaughter : Prop) (spoke : Prop) : expanded abaye son granddaughter spoke → (spoke → ¬son ∧ ¬granddaughter) ∧ expanded abaye False False False := by
  unfold expanded at *
  grind

end Talmud.GranddaughterReading
