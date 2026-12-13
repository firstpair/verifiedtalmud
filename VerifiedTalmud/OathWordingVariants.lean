import VerifiedTalmud.Catalog

namespace Talmud.OathWordingVariants
open Catalog

/- SOURCE: Ketubot 87a:6–7.
MODELING: Compare Rabba and Rav Yosef reporting Rabbi Hiyya on the two forms. Clean marks the second formulation and heir separates heirs from husband. -/

def first (p : Person) (clean : Prop) (heir : Prop) (mayRequire : Prop) := p=«rabbah-b-nachmani» ∧ (mayRequire ↔ heir ∧ ¬clean)

def second (p : Person) (clean : Prop) (heir : Prop) (mayRequire : Prop) := p=«rav-yosef-b-chiyya» ∧ (mayRequire ↔ heir ∨ clean)

theorem preciseDisagreement (clean : Prop) (heir : Prop) (mayRequire : Prop) : ¬(first «rabbah-b-nachmani» clean heir mayRequire ↔ second «rav-yosef-b-chiyya» clean heir mayRequire) ↔ clean := by
  unfold first second at *
  grind

theorem commonPermission (clean : Prop) (heir : Prop) (mayRequire : Prop) : mayRequire → (first «rabbah-b-nachmani» clean heir mayRequire ∧ second «rav-yosef-b-chiyya» clean heir mayRequire ↔ heir ∧ ¬clean) := by
  unfold first second at *
  grind

end Talmud.OathWordingVariants
