import VerifiedTalmud.Catalog

namespace Talmud.RedemptionAssessment
open Catalog

/- SOURCE: Makkot 2b:12–13.
MODELING: Separate the subject redeemed from the valuation basis. The sages value the injured party whereas Rabbi Ishmael's reading uses the payer. -/

def payer (p : Person) (own : Nat) (value : Nat) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ value=own

def sages (injured : Nat) (value : Nat) := value=injured

theorem whenTheBasisMatters (own : Nat) (injured : Nat) (value : Nat) : payer «rabbi-yishmael-b-yohanan-b-berokah» own value ∨ sages injured value → (payer «rabbi-yishmael-b-yohanan-b-berokah» own value ∧ sages injured value ↔ own=injured) := by
  unfold payer sages at *
  grind

theorem higherAssessment (own : Nat) (injured : Nat) (value : Nat) : payer «rabbi-yishmael-b-yohanan-b-berokah» own value ∨ sages injured value → injured<value → payer «rabbi-yishmael-b-yohanan-b-berokah» own value ∧ ¬sages injured value ∧ value-injured=own-injured := by
  unfold payer sages at *
  grind

end Talmud.RedemptionAssessment
