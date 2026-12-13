import VerifiedTalmud.Catalog

namespace Talmud.SingularChamber
open Catalog

/- SOURCE: Chullin 45b:3–4.
MODELING: Abaye proposes a large-only requirement on analogy with the bronchi. The reply distinguishes the plural expression. Treat the broader reading as a competing interpretation of the term alone. -/

def analogy (p : Person) (large : Prop) := p=abaye ∧ large

def unrestricted (small : Prop) (large : Prop) := small ∨ large

theorem witnessSeparatingTheReadings (small : Prop) (large : Prop) : unrestricted small large ∧ ¬analogy abaye large ↔ small ∧ ¬large := by
  unfold analogy unrestricted at *
  grind

theorem evidenceThatCannotDistinguish (large : Prop) : analogy abaye large → (unrestricted True large ∧ unrestricted False large) := by
  unfold analogy unrestricted at *
  grind

end Talmud.SingularChamber
