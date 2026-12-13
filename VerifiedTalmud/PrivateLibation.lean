import VerifiedTalmud.Catalog

namespace Talmud.PrivateLibation
open Catalog
set_option autoImplicit false

def need (p : Person) (r l a b : Prop) := p=«rabi» ∧ (¬r ∧ a ∧ (r → l) ∧ (a → b))

theorem distinguish (r l a b : Prop) (x : need «rabi» r l a b) : (¬(l ↔ b) ↔ ¬l) ∧ ¬(r ↔ a) := by
  unfold need at *
  grind

theorem gap : need «rabi» False True True True ∧ need «rabi» False False True True := by
  unfold need at *
  grind

end Talmud.PrivateLibation
