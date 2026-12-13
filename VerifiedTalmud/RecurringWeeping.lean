import VerifiedTalmud.Catalog

namespace Talmud.RecurringWeeping
open Catalog

/- SOURCE: Sanhedrin 104b:5.
MODELING: Yohanan’s account contrasts a single original unwarranted lament with later recurring grief. Later denotes at least one subsequent occurrence. -/

def decree (p : Person) (initial : Prop) (recurs : Prop) (later : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (initial → recurs) ∧ (recurs → later)

theorem singleEventExcluded (initial : Prop) (recurs : Prop) (later : Prop) : decree «rabbi-yochanan-b-napacha» initial recurs later → initial → ¬(initial ∧ ¬later) := by
  unfold decree at *
  grind

theorem converseLimitation  : decree «rabbi-yochanan-b-napacha» False False True ∧ ¬decree «rabbi-yochanan-b-napacha» True False True := by
  unfold decree at *
  grind

end Talmud.RecurringWeeping
