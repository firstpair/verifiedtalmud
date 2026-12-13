import VerifiedTalmud.Catalog

namespace Talmud.HoneyReasons
open Catalog
set_option autoImplicit false

def grounds (p : Person) (l h e : Prop) := p=«rava» ∧ (¬l ∧ (¬h ∨ ¬e))

theorem challenge (h e : Prop) : (¬grounds «rava» False h e) ↔ h ∧ e := by
  unfold grounds at *
  grind

theorem limit (l h : Prop) : (grounds «rava» l h False ∧ ¬grounds «rava» l h True) ↔ ¬l ∧ h := by
  unfold grounds at *
  grind

end Talmud.HoneyReasons
