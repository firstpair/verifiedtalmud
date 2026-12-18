import VerifiedTalmud.Catalog

namespace Talmud.DuplicateContract
open Catalog
set_option autoImplicit false

def explain (p : Person) (f h d : Prop) := p=«abaye» ∧ (f ∨ h ∧ ¬d)

def remission (p : Person) (effective : Prop) := p = «shmuel-(amora)» ∧ effective
def duplicateObjection (p : Person) (duplicates : Prop) := p = «rava» ∧ duplicates

theorem alternative (h d : Prop) :
    (explain «abaye» False h d ↔ h ∧ ¬d) ∧
    (explain «abaye» (remission «shmuel-(amora)» False) h
      (duplicateObjection «rava» d) ↔ h ∧ ¬d) := by
  simp [explain, remission, duplicateObjection]

theorem force (f h d : Prop) (a : explain «abaye» f h d) :
    ((d → f) ∧ (¬f → ¬d ∧ h)) ∧
    (duplicateObjection «rava» d → remission «shmuel-(amora)» f) := by
  simp [explain, remission, duplicateObjection] at *
  grind

end Talmud.DuplicateContract
