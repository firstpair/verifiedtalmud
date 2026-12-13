import VerifiedTalmud.Catalog

namespace Talmud.LevirateContinuity
open Catalog
set_option autoImplicit false

def partake (p : Person) (a e : Prop) := (p=«rav» ∧ e) ∨ (p=«shmuel-(amora)» ∧ (e ↔ a))

theorem dispute (a e f : Prop) (h : partake «rav» a e) (k : partake «shmuel-(amora)» a f) : (e ∧ ¬f) ↔ ¬a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold partake at *
  grind

theorem continuity (a e f : Prop) (h : partake «rav» a e) (k : partake «shmuel-(amora)» a f) : (e ↔ f) ↔ a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold partake at *
  grind

end Talmud.LevirateContinuity
