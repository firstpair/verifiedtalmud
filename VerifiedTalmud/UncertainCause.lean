import VerifiedTalmud.Catalog

namespace Talmud.UncertainCause
open Catalog
set_option autoImplicit false

def application (p : Person) (e c d : Prop) := p=«rava» ∧ (e ∧ c ∧ d)

theorem distinct (e c d : Prop) (x : application «rava» e c d) : ¬application «rava» (¬e) c d ∧ ¬application «rava» e (¬c) d := by
  unfold application at *
  grind

theorem missing (e c : Prop) (x : ¬application «rava» e c True) (h : e) : ¬c ∧ ¬application «rava» e c False := by
  unfold application at *
  grind

end Talmud.UncertainCause
