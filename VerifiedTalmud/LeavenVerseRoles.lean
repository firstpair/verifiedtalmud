import VerifiedTalmud.Catalog

namespace Talmud.LeavenVerseRoles
open Catalog
set_option autoImplicit false

def reading (p : Person) (b f : Prop) := (p=«rabbi-yoshiah» ∧ b ∧ ¬f) ∨ (p=«rabbi-yitzhak» ∧ ¬b ∧ f)

theorem allocation (b f : Prop) (h : reading «rabbi-yoshiah» b f ∨ reading «rabbi-yitzhak» b f) : (b ↔ ¬f) ∧ (b ↔ reading «rabbi-yoshiah» b f) := by
  have distinct : «rabbi-yoshiah» ≠ «rabbi-yitzhak» := by decide
  unfold reading at *
  grind

theorem missing (b f : Prop) : (¬reading «rabbi-yoshiah» b f ∧ ¬reading «rabbi-yitzhak» b f) ↔ (b ↔ f) := by
  have distinct : «rabbi-yoshiah» ≠ «rabbi-yitzhak» := by decide
  unfold reading at *
  grind

end Talmud.LeavenVerseRoles
