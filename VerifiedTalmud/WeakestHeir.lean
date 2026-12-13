import VerifiedTalmud.Catalog

namespace Talmud.WeakestHeir
open Catalog
set_option autoImplicit false

def award (p : Person) (h w : Prop) := (p=«rabbi-akiva» ∧ h) ∨ (p=«rabbi-tarfon» ∧ w)

theorem exclusive (h w : Prop) : (award «rabbi-akiva» h w ∧ ¬ award «rabbi-tarfon» h w) ↔ h ∧ ¬w := by
  have distinct : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  unfold award at *
  grind

theorem overlap (h w : Prop) : (award «rabbi-akiva» h w ↔ award «rabbi-tarfon» h w) ↔ (h ↔ w) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-tarfon» := by decide
  unfold award at *
  grind

end Talmud.WeakestHeir
