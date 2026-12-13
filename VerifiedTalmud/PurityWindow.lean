import VerifiedTalmud.Catalog

namespace Talmud.PurityWindow
open Catalog
set_option autoImplicit false

def accepts (p : Person) (present tight : Bool) :=
  present && (p = «abaye» || tight)

theorem disputed (c t : Bool) :
    accepts «abaye» c t ≠ accepts «rava» c t ↔ c = true ∧ t = false := by
  cases c <;> cases t <;> decide

theorem entailment (c t : Bool) (h : accepts «rava» c t = true) :
    accepts «abaye» c t = true := by
  cases c <;> cases t <;> revert h <;> decide

end Talmud.PurityWindow
