import VerifiedTalmud.Catalog

namespace Talmud.DepartedThird
open Catalog
set_option autoImplicit false

def canInvite (p : Person) (o t c : Prop) := p=«rav» ∧ ((o ∧ c) ∨ (¬o ∧ t))

theorem underdetermined (t c : Prop) : (canInvite «rav» True t c ↔ canInvite «rav» True (¬t) c) := by
  unfold canInvite at *
  grind

theorem separate (o t : Prop) (h : canInvite «rav» o t False) : ¬o ∧ t := by
  unfold canInvite at *
  grind

end Talmud.DepartedThird
