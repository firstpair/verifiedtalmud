import VerifiedTalmud.Catalog

namespace Talmud.AlternativeGrounds
open Catalog
set_option autoImplicit false

def accounts (p : Person) (z i t : Prop) := p=«rabbah-b-nachmani» ∧ ((z ∨ i) ∧ (z → t) ∧ (i → t))

theorem effect (z i t : Prop) (x : accounts «rabbah-b-nachmani» z i t) : t ∧ (¬z → i) := by
  unfold accounts at *
  grind

theorem limit : accounts «rabbah-b-nachmani» True False True ∧ accounts «rabbah-b-nachmani» False True True ∧ ¬accounts «rabbah-b-nachmani» False False True := by
  unfold accounts at *
  grind

end Talmud.AlternativeGrounds
