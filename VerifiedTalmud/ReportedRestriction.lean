import VerifiedTalmud.Catalog

namespace Talmud.ReportedRestriction
open Catalog
set_option autoImplicit false

def record (p : Person) (a c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬a ∧ c)

theorem divergence (a c : Prop) (h : record «rabbi-yochanan-b-napacha» a c) : ¬(a ↔ c) ∧ (c ↔ ¬a) := by
  unfold record at *
  grind

theorem attribution (a c : Prop) (x : record «rabbi-yochanan-b-napacha» a c) : ¬ record «rabbi-yochanan-b-napacha» c a ∧ ¬ record «rabbi-yochanan-b-napacha» c c := by
  unfold record at *
  grind

end Talmud.ReportedRestriction
