import VerifiedTalmud.Catalog

namespace Talmud.InvalidConsideration
open Catalog
set_option autoImplicit false

def invalid (p : Person) (r g : Prop) := (p=«rav» ∧ r ∧ ¬g) ∨ (p=«shmuel-(amora)» ∧ ¬r ∧ g)

theorem opposite (r g : Prop) : (invalid «rav» r g ∨ invalid «shmuel-(amora)» r g) ↔ ¬(r ↔ g) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold invalid at *
  grind

theorem test (r g : Prop) (h : invalid «rav» r g ∨ invalid «shmuel-(amora)» r g) : (invalid «shmuel-(amora)» r g ↔ g) ∧ (invalid «rav» r g ↔ ¬g) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold invalid at *
  grind

end Talmud.InvalidConsideration
