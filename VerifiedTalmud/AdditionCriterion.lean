import VerifiedTalmud.Catalog

namespace Talmud.AdditionCriterion
open Catalog
set_option autoImplicit false

def eligible (p : Person) (a v : Prop) := p=«rabbi-berekhyah» ∧ (a ∧ v)

theorem omitted (a v : Prop) : (a ∧ ¬ eligible «rabbi-berekhyah» a v) ↔ a ∧ ¬v := by
  unfold eligible at *
  grind

theorem contrast (a v w : Prop) : (eligible «rabbi-berekhyah» a v ∧ ¬eligible «rabbi-berekhyah» a w) ↔ a ∧ v ∧ ¬w := by
  unfold eligible at *
  grind

end Talmud.AdditionCriterion
