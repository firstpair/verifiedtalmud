import VerifiedTalmud.Catalog

namespace Talmud.FruitCarrierReadings
open Catalog

/- SOURCE: Shabbat 92a:3.
MODELING: Compare the two attributions exactly as reported in this paragraph in the partial transfer case without settling any subsequent reversal. -/

def firstRule (p : Person) (hand : Prop) (liable : Prop) := p=abaye ∧ (liable ↔ hand)

def secondRule (p : Person) (hand : Prop) (liable : Prop) := p=rava ∧ (liable ↔ ¬hand)

theorem exclusiveReadings (hand : Prop) (liable : Prop) : firstRule abaye hand liable ↔ ¬secondRule rava hand liable := by
  unfold firstRule secondRule at *
  grind

theorem dualReversal (hand : Prop) (liable : Prop) : firstRule abaye hand liable → ∀ h : Prop, secondRule rava h liable → ¬(hand ↔ h) := by
  unfold firstRule secondRule at *
  grind

end Talmud.FruitCarrierReadings
