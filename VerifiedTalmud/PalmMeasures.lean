import VerifiedTalmud.Catalog

namespace Talmud.PalmMeasures
open Catalog
set_option autoImplicit false

def lengths (p : Person) (m l : Nat) := p=«rabbi-tarfon» ∧ (m=18 ∧ l=24)

theorem difference (m l : Nat) (h : lengths «rabbi-tarfon» m l) : l-m=6 ∧ l>20 ∧ m>15 := by
  unfold lengths at *
  grind

theorem dispute (m l x : Nat) (h : lengths «rabbi-tarfon» m l) : (20≤x ∧ x<l) ↔ (m+2≤x ∧ x<m+6) := by
  unfold lengths at *
  grind

end Talmud.PalmMeasures
