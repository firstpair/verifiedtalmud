import VerifiedTalmud.Catalog

namespace Talmud.MatsAsEvidence
open Catalog
set_option autoImplicit false

def compatible (p : Person) (j m : Prop) := (j → ¬m) ∧ ((p=«rav» ∧ ¬m) ∨ (p=«shmuel-(amora)» ∧ m))

theorem exclusion (j m : Prop) (h : compatible «shmuel-(amora)» j m) : ¬j ∧ ¬compatible «rav» j m := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold compatible at *
  grind

theorem evidence : compatible «rav» True False ∧ compatible «rav» False False := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold compatible at *
  grind

end Talmud.MatsAsEvidence
