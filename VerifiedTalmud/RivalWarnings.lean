import VerifiedTalmud.Catalog

namespace Talmud.RivalWarnings
open Catalog

/- SOURCE: Chullin 82b:14–19.
MODELING: Compare the two reported positions of Judah on uncertain warnings. Test whether an uncertain warning can count apart from other liability questions. -/

def rivalWarnings (p : Person) (certain : Prop) (uncertain : Prop) (accepts : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (certain ∨ (uncertain ∧ accepts))

theorem criterion (certain : Prop) (uncertain : Prop) : rivalWarnings «rabbi-yehudah-b-ilai» certain uncertain True ∧ ¬rivalWarnings «rabbi-yehudah-b-ilai» certain uncertain False ↔ uncertain ∧ ¬certain := by
  unfold rivalWarnings at *
  grind

theorem consequence (certain : Prop) (uncertain : Prop) : rivalWarnings «rabbi-yehudah-b-ilai» certain uncertain True ∧ rivalWarnings «rabbi-yehudah-b-ilai» certain uncertain False ↔ certain := by
  unfold rivalWarnings at *
  grind

end Talmud.RivalWarnings
