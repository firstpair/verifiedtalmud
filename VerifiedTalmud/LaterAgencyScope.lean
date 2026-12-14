import VerifiedTalmud.Catalog

namespace Talmud.LaterAgencyScope
open Catalog
set_option autoImplicit false

def exceptionCase (p : Person) (s a l : Prop) := p=«rava» ∧ ((s ∧ a → ¬l) ∧ (s ∧ ¬a → ¬l))

theorem invariant (s a l : Prop) (x : exceptionCase «rava» s a l) : (s → ¬l) ∧ (l → ¬s) := by
  unfold exceptionCase at *
  grind

theorem identity (s l : Prop) : (exceptionCase «rava» s True l ↔ exceptionCase «rava» s False l) ∧ (¬s → exceptionCase «rava» s True True ∧ exceptionCase «rava» s True False) := by
  unfold exceptionCase at *
  grind

end Talmud.LaterAgencyScope
