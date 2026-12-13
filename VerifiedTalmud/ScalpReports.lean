import VerifiedTalmud.Catalog

namespace Talmud.ScalpReports
open Catalog
set_option autoImplicit false

def fit (p : Person) (s f b : Prop) := p=«rava» ∧ (b ∧ (s → ¬f))

theorem gap (f b : Prop) : (fit «rava» False f b ∧ ¬fit «rava» True f b) ↔ f ∧ b := by
  unfold fit at *
  grind

theorem consensus (f b : Prop) : (fit «rava» False f b ↔ fit «rava» True f b) ↔ ¬b ∨ ¬f := by
  unfold fit at *
  grind

end Talmud.ScalpReports
