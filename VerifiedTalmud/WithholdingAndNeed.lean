import VerifiedTalmud.Catalog

namespace Talmud.WithholdingAndNeed
open Catalog

/- SOURCE: Berakhot 63a:18–19.
MODELING: Assume gifts are due. Compare Yohanan's two predictions for withholding with the prediction for giving. Test the internal logic of the homilies, not empirical causation. -/

def warning (p : Person) (gave : Prop) (priest : Prop) (gifts : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬gave → priest ∧ gifts)

def promise (p : Person) (gave : Prop) (wealth : Prop) := p=«rav-nahman-b-yitzhak» ∧ (gave → wealth)

theorem disjunction (gave : Prop) (priest : Prop) (gifts : Prop) (wealth : Prop) : warning «rabbi-yochanan-b-napacha» gave priest gifts → promise «rav-nahman-b-yitzhak» gave wealth → wealth ∨ (priest ∧ gifts) := by
  unfold warning promise at *
  grind

theorem absenceOfWealth (gave : Prop) (priest : Prop) (gifts : Prop) (wealth : Prop) : warning «rabbi-yochanan-b-napacha» gave priest gifts → promise «rav-nahman-b-yitzhak» gave wealth → ¬wealth → ¬gave ∧ priest ∧ gifts := by
  unfold warning promise at *
  grind

end Talmud.WithholdingAndNeed
