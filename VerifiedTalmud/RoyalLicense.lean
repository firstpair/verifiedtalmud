import VerifiedTalmud.Catalog

namespace Talmud.RoyalLicense
open Catalog
set_option autoImplicit false

def license (p : Person) (l i : Prop) := i ∨ (p=«shmuel-(amora)» ∧ l)

theorem divide (l i : Prop) : (license «shmuel-(amora)» l i ∧ ¬license «rav» l i) ↔ l ∧ ¬i := by
  have diff : «rav» ≠ «shmuel-(amora)» := by decide
  unfold license at *
  grind

theorem consistent (l i : Prop) (x : license «rav» l i) : license «shmuel-(amora)» l i ∧ license «shmuel-(amora)» (¬l) i := by
  have diff : «rav» ≠ «shmuel-(amora)» := by decide
  unfold license at *
  grind

end Talmud.RoyalLicense
