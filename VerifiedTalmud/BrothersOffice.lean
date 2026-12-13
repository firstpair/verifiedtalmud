import VerifiedTalmud.Catalog

namespace Talmud.BrothersOffice
open Catalog
set_option autoImplicit false

def office (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬(a ∧ b))

theorem repair (a b : Prop) (x : ¬office «rabbi-yochanan-b-napacha» a b) : office «rabbi-yochanan-b-napacha» False b ∧ office «rabbi-yochanan-b-napacha» a False ∧ a ∧ b := by
  unfold office at *
  grind

theorem maximal (a b : Prop) : (office «rabbi-yochanan-b-napacha» a b ∧ (¬a → ¬office «rabbi-yochanan-b-napacha» True b) ∧ (¬b → ¬office «rabbi-yochanan-b-napacha» a True)) ↔ (a ↔ ¬b) := by
  unfold office at *
  grind

end Talmud.BrothersOffice
