import VerifiedTalmud.Catalog

namespace Talmud.HorseChainPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:6.
MODELING: Separate the proposed functional resolution of the ornament objection and the comparison with Shimon on a possible groove. Ignore other conditions of use. -/

def functionTest (decorative : Prop) (leads : Prop) := ¬decorative ∨ leads

def strict (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) := usable ↔ (¬decorative ∨ leads) ∧ ¬groove

def analogy (p : Person) (decorative : Prop) (leads : Prop) (usable : Prop) := p=«shimon-bar-yochai» ∧ (usable ↔ ¬decorative ∨ leads)

theorem twoIndependentGates (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) : analogy «shimon-bar-yochai» decorative leads usable → (¬strict decorative leads groove usable ↔ functionTest decorative leads ∧ groove) := by
  unfold functionTest strict analogy at *
  grind

theorem noUseArgumentFromDraggingAlone (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) : decorative → ¬leads → analogy «shimon-bar-yochai» decorative leads usable → ¬usable ∧ strict decorative leads groove usable := by
  unfold strict analogy at *
  grind

end Talmud.HorseChainPurpose
