import VerifiedTalmud.Catalog

namespace Talmud.HiddenWorks
open Catalog
set_option autoImplicit false

def protection (p : Person) (g s : Prop) := (p=«moses» ∧ s) ∨ (p=«king-david» ∧ g)

theorem support (g s : Prop) : (protection «moses» g s ∧ protection «king-david» g s) ↔ g ∧ s := by
  have distinct : «moses» ≠ «king-david» := by decide
  unfold protection at *
  grind

theorem difference (g s : Prop) : ¬(protection «moses» g s ↔ protection «king-david» g s) ↔ ¬(g ↔ s) := by
  have distinct : «moses» ≠ «king-david» := by decide
  unfold protection at *
  grind

end Talmud.HiddenWorks
