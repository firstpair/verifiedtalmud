import VerifiedTalmud.Catalog

namespace Talmud.PersonalFine
open Catalog
set_option autoImplicit false

def claim (p : Person) (o w : Prop) := p=«rabbi-akiva» ∧ (¬(o ∧ w))

theorem waiver (o w : Prop) (h : ¬claim «rabbi-akiva» o w) : o ∧ w ∧ claim «rabbi-akiva» o False := by
  unfold claim at *
  grind

theorem difference (o : Prop) : (claim «rabbi-akiva» o False ∧ ¬claim «rabbi-akiva» o True) ↔ o := by
  unfold claim at *
  grind

end Talmud.PersonalFine
