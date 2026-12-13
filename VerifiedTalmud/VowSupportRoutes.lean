import VerifiedTalmud.Catalog

namespace Talmud.VowSupportRoutes
open Catalog

/- SOURCE: Chagigah 10a:6–7.
MODELING: Compare Rabbi Eliezer's twofold allocation with Rabbi Yehoshua's reading of the oath in anger. Model interpretive premises without ruling on them. -/

def twofold (p : Person) (binds : Prop) (releases : Prop) := p=Person.eliezer ∧ binds ∧ releases

def psalm (p : Person) (wrath : Prop) (retracts : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ wrath ∧ retracts

theorem commonObstacle (binds : Prop) (releases : Prop) (wrath : Prop) (retracts : Prop) : ¬releases → ¬retracts → ¬(twofold Person.eliezer binds releases ∨ psalm «rabbi-yehoshua-b-hananyah» wrath retracts) := by
  unfold twofold psalm at *
  grind

theorem distinguishingSupport (binds : Prop) (releases : Prop) (wrath : Prop) (retracts : Prop) : binds → wrath → (¬(twofold Person.eliezer binds releases ↔ psalm «rabbi-yehoshua-b-hananyah» wrath retracts) ↔ ¬(releases ↔ retracts)) := by
  unfold twofold psalm at *
  grind

end Talmud.VowSupportRoutes
