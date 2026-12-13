import VerifiedTalmud.Catalog

namespace Talmud.RooftopTime
open Catalog
set_option autoImplicit false

def rooftop (p : Person) (e m s : Prop) := p=«rav» ∧ ((e ∧ m → ¬s) ∧ (¬e → s))

theorem distinction (e m s : Prop) (x : rooftop «rav» e m s) (h : m) : (s ↔ ¬e) ∧ (e → ¬s) := by
  unfold rooftop at *
  grind

theorem separate (m : Prop) : rooftop «rav» False m True ∧ (rooftop «rav» True m True ↔ ¬m) := by
  unfold rooftop at *
  grind

end Talmud.RooftopTime
