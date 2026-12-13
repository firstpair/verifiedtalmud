import VerifiedTalmud.Catalog

namespace Talmud.KetubahPresence
open Catalog
set_option autoImplicit false

def condition (p : Person) (a h : Prop) := p=«rav» ∧ a ∨ p=«shmuel-(amora)» ∧ h

theorem ordering (a h : Prop) (x : a → h) : (condition «rav» a h → condition «shmuel-(amora)» a h) ∧ ((condition «shmuel-(amora)» a h ∧ ¬condition «rav» a h) ↔ h ∧ ¬a) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold condition at *
  grind

theorem gap (a h : Prop) : (¬(condition «rav» a h ↔ condition «shmuel-(amora)» a h)) ↔ (a ↔ ¬h) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold condition at *
  grind

end Talmud.KetubahPresence
