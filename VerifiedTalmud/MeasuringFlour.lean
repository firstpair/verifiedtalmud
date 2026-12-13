import VerifiedTalmud.Catalog

namespace Talmud.MeasuringFlour
open Catalog
set_option autoImplicit false

def position (p : Person) (a s : Prop) := p=«rav» ∧ a ∨ p=«shmuel-(amora)» ∧ ¬a ∧ s

theorem align (a : Prop) (x : position «rav» a True) : ¬ position «shmuel-(amora)» a True ∧ position «shmuel-(amora)» (¬a) True := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold position at *
  grind

theorem identity (a s : Prop) (h : position «shmuel-(amora)» a s) : ¬(a ↔ s) ∧ position «rav» s s ∧ ¬ position «rav» a s := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold position at *
  grind

end Talmud.MeasuringFlour
