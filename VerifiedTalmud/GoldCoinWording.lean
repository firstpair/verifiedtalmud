import VerifiedTalmud.Catalog

namespace Talmud.GoldCoinWording
open Catalog

/- SOURCE: Shevuot 40a:6–7.
MODELING: Compare the proposed inference from emphatic wording with Rav Ashi's normalization. For the specified silver response, test liability only through the coin reading. -/

def contrast (explicitCoin : Prop) (coinReading : Prop) := coinReading ↔ explicitCoin

def normalized (p : Person) (coinReading : Prop) := p=«rav-ashi» ∧ coinReading

def test (coinReading : Prop) (liability : Prop) := liability ↔ coinReading

theorem contestedImplication (explicitCoin : Prop) (coinReading : Prop) : normalized «rav-ashi» coinReading → (¬contrast explicitCoin coinReading ↔ ¬explicitCoin) := by
  unfold contrast normalized at *
  grind

theorem evidentiaryLimit (explicitCoin : Prop) (coinReading : Prop) (liability : Prop) : test coinReading liability → ¬explicitCoin → liability → normalized «rav-ashi» coinReading ∧ ¬contrast explicitCoin coinReading := by
  unfold contrast normalized test at *
  grind

end Talmud.GoldCoinWording
