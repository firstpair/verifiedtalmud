import VerifiedTalmud.Catalog

namespace Talmud.BurningVenue
open Catalog
set_option autoImplicit false

/- Inputs mean derivative impurity and acquisition inside, respectively. -/
def inside (p : Person) (derivative here : Prop) :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ derivative) ∨ (p = «rabbi-akiva» ∧ here)

theorem schools (d h : Prop) :
    ((inside «rabbi-eliezer-b-hyrcanus» d h ∨ inside «rabbi-akiva» d h) ↔ ¬(¬d ∧ ¬h)) ∧
    ((inside «rabbi-eliezer-b-hyrcanus» d h ∧ inside «rabbi-akiva» d h) ↔ d ∧ h) := by
  have hn : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold inside
  grind

theorem split (d h : Prop) :
    ((d ∨ h) ∧ ¬(d ∧ h)) ↔
    ¬(inside «rabbi-eliezer-b-hyrcanus» d h ↔ inside «rabbi-akiva» d h) := by
  have hn : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold inside
  grind

end Talmud.BurningVenue
