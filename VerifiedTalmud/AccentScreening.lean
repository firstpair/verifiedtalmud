import VerifiedTalmud.Catalog

namespace Talmud.AccentScreening
open Catalog

/- SOURCE: Kiddushin 71b:2.
MODELING: Yosef’s speech indicator and the later caution. Fraud means a live concern about imitation, not proven wrongdoing. -/

def earlier (p : Person) (accent : Prop) := p=«rav-yosef-b-chiyya» ∧ accent

def later (accent : Prop) (fraud : Prop) := accent ∧ ¬fraud

theorem shift (accent : Prop) (fraud : Prop) : earlier «rav-yosef-b-chiyya» accent ∧ ¬later accent fraud ↔ accent ∧ fraud := by
  unfold earlier later at *
  grind

theorem stableResult (accent : Prop) (fraud : Prop) : (earlier «rav-yosef-b-chiyya» accent ↔ later accent fraud) ↔ (accent → ¬fraud) := by
  unfold earlier later at *
  grind

end Talmud.AccentScreening
