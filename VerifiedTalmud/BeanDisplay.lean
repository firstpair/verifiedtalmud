import VerifiedTalmud.Catalog

namespace Talmud.BeanDisplay
open Catalog
set_option autoImplicit false

def passes (p : Person) (surface interior : Prop) :=
  (surface → interior) ∧ (p = «abba-shaul» → ¬surface ∧ ¬interior)

theorem uniform (q : Person) (h : q ≠ «abba-shaul») (clean : Prop) :
    passes q clean clean ∧ ¬passes «abba-shaul» clean clean ↔ clean := by
  unfold passes at *
  grind

theorem deception (s i : Prop) (q : Person) (h : q ≠ «abba-shaul») :
    ¬passes q s i ∧ ¬passes «abba-shaul» s i ↔ s ∧ ¬i := by
  unfold passes at *
  grind

end Talmud.BeanDisplay
