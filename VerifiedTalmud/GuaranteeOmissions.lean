import VerifiedTalmud.Catalog

namespace Talmud.GuaranteeOmissions
open Catalog

/- SOURCE: Ketubot 51b:3–5.
MODELING: Test Meir's proposed document distinction against the baraita on assets available when the guarantee is omitted. Debt and marriage denote the two document classes. Guaranteed marks recourse beyond free assets. -/

def listing (p : Person) (debt : Prop) (marriage : Prop) (guaranteed : Prop) := p=«rabbi-meir» ∧ (debt ∨ marriage → ¬guaranteed)

def special (debt : Prop) (marriage : Prop) (guaranteed : Prop) := (debt → ¬guaranteed) ∧ (marriage → guaranteed)

theorem discriminatingClause (debt : Prop) (marriage : Prop) (guaranteed : Prop) : listing «rabbi-meir» debt marriage guaranteed → (¬special debt marriage guaranteed ↔ marriage) := by
  unfold listing special at *
  grind

theorem positiveRecourse (debt : Prop) (marriage : Prop) (guaranteed : Prop) : listing «rabbi-meir» debt marriage guaranteed → guaranteed → ¬debt ∧ ¬marriage := by
  unfold listing at *
  grind

end Talmud.GuaranteeOmissions
