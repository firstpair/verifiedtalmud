import VerifiedTalmud.Catalog

namespace Talmud.OmittedProhibition
open Catalog

/- SOURCE: Nazir 38b:5–7.
MODELING: Model Pappa's count objection and the proposed list containing omissions. Count only relevant categories, leaving the later response open. -/

def countRule (p : Person) (listed : Nat) (relevant : Nat) (omitted : Nat) := p=«rav-pappa» ∧ listed=5 ∧ relevant=listed+omitted

def answer (p : Person) (omitted : Nat) := p=abaye ∧ 2≤omitted

theorem singleOmission (listed : Nat) (relevant : Nat) (omitted : Nat) : countRule «rav-pappa» listed relevant omitted → relevant=6 → ¬answer abaye omitted := by
  unfold countRule answer at *
  grind

theorem necessaryScope (listed : Nat) (relevant : Nat) (omitted : Nat) : countRule «rav-pappa» listed relevant omitted → (answer abaye omitted ↔ 7≤relevant) := by
  unfold countRule answer at *
  grind

end Talmud.OmittedProhibition
