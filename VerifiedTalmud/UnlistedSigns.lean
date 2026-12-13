import VerifiedTalmud.Catalog

namespace Talmud.UnlistedSigns
open Catalog
set_option autoImplicit false

def additional (p : Person) (e l h : Prop) := p=«abaye» ∧ (e ∧ ¬(l ∨ h))

theorem objection (e l : Prop) : (additional «abaye» e l False ∧ ¬ additional «abaye» e l True) ↔ e ∧ ¬l := by
  unfold additional at *
  grind

theorem replacement (e l h : Prop) (x : additional «abaye» e l h) : ¬l ∧ ¬h ∧ ¬ additional «abaye» e l True := by
  unfold additional at *
  grind

end Talmud.UnlistedSigns
