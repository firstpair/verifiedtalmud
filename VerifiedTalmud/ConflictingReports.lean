import VerifiedTalmud.Catalog

namespace Talmud.ConflictingReports
open Catalog
set_option autoImplicit false

def stance (p : Person) (s n v : Prop) := p=«rav-nachman-b-yaakov» ∧ ((v ↔ s ∨ n))

theorem distinct (n v : Prop) (h : stance «rav-nachman-b-yaakov» False n v) : (v ↔ n) ∧ stance «rav-nachman-b-yaakov» True n True := by
  unfold stance at *
  grind

theorem personal (s n v : Prop) (h : stance «rav-nachman-b-yaakov» s n v) (a : ¬v) : ¬s ∧ ¬n ∧ ¬stance «rav-nachman-b-yaakov» True n v := by
  unfold stance at *
  grind

end Talmud.ConflictingReports
