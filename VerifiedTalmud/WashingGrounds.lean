import VerifiedTalmud.Catalog

namespace Talmud.WashingGrounds
open Catalog
set_option autoImplicit false

def grounds (p : Person) (t s e : Prop) := p=«abaye» ∧ (t ∨ s) ∨ p=«rava» ∧ (t ∨ e)

theorem shared (t s e : Prop) (x : e → s) : (grounds «rava» t s e → grounds «abaye» t s e) ∧ ((grounds «abaye» t s e ∧ ¬ grounds «rava» t s e) ↔ ¬t ∧ s ∧ ¬e) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grounds at *
  grind

theorem removeCommon (s e : Prop) : ((grounds «abaye» False s e ↔ grounds «rava» False s e) ↔ (s ↔ e)) ∧ grounds «abaye» True s e ∧ grounds «rava» True s e := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grounds at *
  grind

end Talmud.WashingGrounds
