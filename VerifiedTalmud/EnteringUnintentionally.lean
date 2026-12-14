import VerifiedTalmud.Catalog

namespace Talmud.EnteringUnintentionally
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:4:1.
MODELING: For a traveler already near the town, distinguish Tarfon’s conduct from a separate premise accepting it as precedent. Model Meir's denial only when intent is absent. -/

def caseData (p : Person) (intended : Prop) (entered : Prop) := p=«rabbi-tarfon» ∧ entered ∧ ¬intended

def meir (p : Person) (intended : Prop) (permitted : Prop) := p=«rabbi-meir» ∧ (¬intended → ¬permitted)

def yehuda (p : Person) (intended : Prop) (permitted : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬intended → permitted)

theorem precedentRequired (intended : Prop) (entered : Prop) (permitted : Prop) : caseData «rabbi-tarfon» intended entered → (entered → permitted) → yehuda «rabbi-yehudah-b-ilai» intended permitted ∧ ¬meir «rabbi-meir» intended permitted := by
  unfold caseData meir yehuda at *
  grind

theorem conductAlone (intended : Prop) (entered : Prop) : caseData «rabbi-tarfon» intended entered → meir «rabbi-meir» intended False ∧ yehuda «rabbi-yehudah-b-ilai» intended True := by
  unfold caseData meir yehuda at *
  grind

end Talmud.EnteringUnintentionally
