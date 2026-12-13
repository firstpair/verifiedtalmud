import VerifiedTalmud.Catalog

namespace Talmud.NarrativePair
open Catalog
set_option autoImplicit false

def report (p : Person) (s f : Prop) := p=«rava» ∧ (s ∧ f)

theorem extra (s f : Prop) : (f ∧ ¬ report «rava» s f) ↔ f ∧ ¬s := by
  unfold report at *
  grind

theorem asymmetry (s f : Prop) (h : report «rava» s f) : ¬ report «rava» False f ∧ f ∧ ¬ report «rava» s False := by
  unfold report at *
  grind

end Talmud.NarrativePair
