import VerifiedTalmud.Catalog

namespace Talmud.ConfidentialDispute
open Catalog

/- SOURCE: Sanhedrin 44b:4–5.
MODELING: In Dimi's account test the proposed address assuming its exposure of a third party would cause shame. Compare permitting reproach itself with permission to reveal another's secret. -/

def concern (p : Person) (reproach : Prop) (exposes : Prop) (shame : Prop) := p=«rav-dimi» ∧ (reproach ∧ exposes → shame)

def constraint (shame : Prop) := ¬shame

theorem contentRestriction (reproach : Prop) (exposes : Prop) (shame : Prop) : concern «rav-dimi» reproach exposes shame → constraint shame → reproach → ¬exposes := by
  unfold concern constraint at *
  grind

theorem noGeneralBan (exposes : Prop) : ¬exposes → concern «rav-dimi» True exposes False ∧ concern «rav-dimi» False exposes False := by
  unfold concern at *
  grind

end Talmud.ConfidentialDispute
