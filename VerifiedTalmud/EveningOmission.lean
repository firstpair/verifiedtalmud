import VerifiedTalmud.Catalog

namespace Talmud.EveningOmission
open Catalog
set_option autoImplicit false

def policy (p : Person) (f r : Prop) := p=«amemar» ∧ (r ↔ ¬f) ∨ p=«rav-ashi» ∧ ¬r

theorem split (f : Prop) : policy «amemar» f True ∧ ¬policy «rav-ashi» f True ↔ ¬f := by
  have distinct : «amemar» ≠ «rav-ashi» := by decide
  unfold policy at *
  grind

theorem common (f r : Prop) : policy «amemar» f r ∧ policy «rav-ashi» f r ↔ f ∧ ¬r := by
  have distinct : «amemar» ≠ «rav-ashi» := by decide
  unfold policy at *
  grind

end Talmud.EveningOmission
