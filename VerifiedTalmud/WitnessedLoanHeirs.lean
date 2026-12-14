import VerifiedTalmud.Catalog

namespace Talmud.WitnessedLoanHeirs
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:6:2.
MODELING: Restrict Rav's reported analogy to an oral loan attested by witnesses. Use encumbered as a status for collection here. -/

def limit (encumbered : Prop) (recoverable : Prop) := encumbered → ¬recoverable

def classification (p : Person) (encumbered : Prop) (heirs : Prop) := p=rav ∧ (heirs → encumbered)

theorem extension (encumbered : Prop) (heirs : Prop) (recoverable : Prop) : limit encumbered recoverable → classification rav encumbered heirs → heirs → ¬recoverable := by
  unfold limit classification at *
  grind

theorem locatingTheObjection (encumbered : Prop) (heirs : Prop) (recoverable : Prop) : heirs → recoverable → (classification rav encumbered heirs ↔ ¬limit encumbered recoverable) := by
  unfold limit classification at *
  grind

end Talmud.WitnessedLoanHeirs
