import VerifiedTalmud.Catalog

namespace Talmud.RetainedQuarter
open Catalog
set_option autoImplicit false

def barred (p : Person) (s t : Nat) := p=«rav-nachman-b-yaakov» ∧ t ≤ 4*s ∨ p=«abaye» ∧ 0<s

theorem split (s t : Nat) : (barred «abaye» s t ∧ ¬barred «rav-nachman-b-yaakov» s t) ↔ 0<s ∧ 4*s<t := by
  have distinct : «rav-nachman-b-yaakov» ≠ «abaye» := by decide
  unfold barred at *
  grind

theorem scale (s t : Nat) (h : 0<t) (x : barred «rav-nachman-b-yaakov» s t) : barred «abaye» s t ∧ barred «rav-nachman-b-yaakov» (s+s) (t+t) := by
  have distinct : «rav-nachman-b-yaakov» ≠ «abaye» := by decide
  unfold barred at *
  grind

end Talmud.RetainedQuarter
