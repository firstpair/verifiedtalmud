import VerifiedTalmud.Catalog

namespace Talmud.TerumaExposure
open Catalog

/- SOURCE: Pesachim 20b:10.
MODELING: Compare the target conditions of Eliezer and Joshua for doubtful impurity. Either initial condition may already meet one target. -/

def secure (p : Person) (hidden : Prop) (covered : Prop) := p=Person.eliezer ∧ hidden ∧ covered

def expose (p : Person) (hidden : Prop) (covered : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬hidden ∧ ¬covered

theorem mixedConditions (hidden : Prop) (covered : Prop) : ¬secure Person.eliezer hidden covered ∧ ¬expose «rabbi-yehoshua-b-hananyah» hidden covered ↔ ¬(hidden ↔ covered) := by
  unfold secure expose at *
  grind

theorem bothChangesNecessary (hidden : Prop) (covered : Prop) : secure Person.eliezer hidden covered → ∀ h c : Prop, expose «rabbi-yehoshua-b-hananyah» h c → ¬(h ↔ hidden) ∧ ¬(c ↔ covered) := by
  unfold secure expose at *
  grind

end Talmud.TerumaExposure
