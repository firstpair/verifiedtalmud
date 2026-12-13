import VerifiedTalmud.Catalog

namespace Talmud.PairedNames
open Catalog
set_option autoImplicit false

def reading (p : Person) (r h : Prop) := (p=«rav» ∧ (h ↔ r)) ∨ (p=«shmuel-(amora)» ∧ (h ↔ ¬r))

theorem opposition (r x y : Prop) (u : reading «rav» r x) (v : reading «shmuel-(amora)» r y) : (x ↔ ¬y) ∧ (x ∨ y) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

theorem reverse (r x y : Prop) : (reading «rav» r x ∧ reading «shmuel-(amora)» r y) ↔ (reading «rav» (¬r) y ∧ reading «shmuel-(amora)» (¬r) x) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

end Talmud.PairedNames
