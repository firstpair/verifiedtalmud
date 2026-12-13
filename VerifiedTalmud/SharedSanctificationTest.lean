import VerifiedTalmud.Catalog

namespace Talmud.SharedSanctificationTest
open Catalog

/- SOURCE: Zevachim 19b:5–10.
MODELING: Compare the initial clothing-only answer with the test repeated by Rabbi Yonatan for a nonclothing omission. Flags mean indispensable for the sons and High Priest respectively. Do not identify generations of Yonatan. -/

def initial (p : Person) (priest : Prop) (clothing : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (priest → clothing)

def shared (p : Person) (sons : Prop) (priest : Prop) := p=«rabbi-yonatan» ∧ (sons → priest) ∧ (¬sons → ¬priest)

theorem morningChallenge (sons : Prop) (priest : Prop) (clothing : Prop) : shared «rabbi-yonatan» sons priest → sons → (¬initial «rabbi-yochanan-b-napacha» priest clothing ↔ ¬clothing) := by
  unfold initial shared at *
  grind

theorem compatibleOmission (sons : Prop) (priest : Prop) (clothing : Prop) : ¬clothing → (initial «rabbi-yochanan-b-napacha» priest clothing ∧ shared «rabbi-yonatan» sons priest ↔ ¬sons ∧ ¬priest) := by
  unfold initial shared at *
  grind

end Talmud.SharedSanctificationTest
