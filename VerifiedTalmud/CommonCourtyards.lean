import VerifiedTalmud.Catalog

namespace Talmud.CommonCourtyards
open Catalog

/- SOURCE: Eruvin 91b:5–6.
MODELING: For courtyard vessels in the stated complex test the dispute about carrying into the alley. Shared and forgot represent the common ownership setting and missing eruv in the passage. -/

def simeon (p : Person) (shared : Prop) (forgot : Prop) (allowed : Prop) := p=«shimon-bar-yochai» ∧ (shared ∧ forgot → allowed)

def ordinary (shared : Prop) (forgot : Prop) (crossing : Prop) (allowed : Prop) := shared ∧ forgot → (allowed ↔ ¬crossing)

theorem witnessToConflict (shared : Prop) (forgot : Prop) (crossing : Prop) : shared → forgot → (¬(simeon «shimon-bar-yochai» shared forgot True ∧ ordinary shared forgot crossing True) ∧ ¬(simeon «shimon-bar-yochai» shared forgot False ∧ ordinary shared forgot crossing False) ↔ crossing) := by
  unfold simeon ordinary at *
  grind

theorem limitsOfTheList (shared : Prop) (forgot : Prop) (allowed : Prop) : shared → ¬allowed → simeon «shimon-bar-yochai» shared forgot allowed → ¬forgot ∧ simeon «shimon-bar-yochai» shared forgot True := by
  unfold simeon at *
  grind

end Talmud.CommonCourtyards
