import VerifiedTalmud.Catalog

namespace Talmud.ChamberClassification
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:4:4.
MODELING: Compare Akiva’s treatment of the flush chamber for sacred use with the sages’ doorway test. Keep separate any consequence of entry while impure. -/

def wall (p : Person) (flush : Prop) (sacred : Prop) := p=Person.akiva ∧ (flush → sacred)

def door (inward : Prop) (sacred : Prop) := sacred ↔ inward

theorem conflict (flush : Prop) (inward : Prop) (sacred : Prop) : flush → ¬inward → ¬(wall Person.akiva flush sacred ∧ door inward sacred) := by
  unfold wall door at *
  grind

theorem requiredOrientation (flush : Prop) (inward : Prop) (sacred : Prop) : flush → (wall Person.akiva flush sacred ∧ door inward sacred ↔ inward ∧ sacred) := by
  unfold wall door at *
  grind

end Talmud.ChamberClassification
