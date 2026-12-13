import VerifiedTalmud.Catalog

namespace Talmud.ScholarAndBystander
open Catalog

/- SOURCE: Sanhedrin 99b:14.
MODELING: Treat each proposed definition as a test in isolation. Keep insulting a scholar separate from insulting another in a scholar's presence. -/

def ravRule (p : Person) (scholarTarget : Prop) (classified : Prop) := p=rav ∧ (classified ↔ scholarTarget)

def john (p : Person) (fellowTarget : Prop) (present : Prop) (classified : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (classified ↔ fellowTarget ∧ present)

theorem agreementCriterion (scholarTarget : Prop) (fellowTarget : Prop) (present : Prop) (classified : Prop) : ravRule rav scholarTarget classified → (john «rabbi-yochanan-b-napacha» fellowTarget present classified ↔ (scholarTarget ↔ fellowTarget ∧ present)) := by
  unfold ravRule john at *
  grind

theorem targetAlone (scholarTarget : Prop) (fellowTarget : Prop) (present : Prop) (classified : Prop) : ¬present → john «rabbi-yochanan-b-napacha» fellowTarget present classified → (¬ravRule rav scholarTarget classified ↔ scholarTarget) := by
  unfold ravRule john at *
  grind

end Talmud.ScholarAndBystander
