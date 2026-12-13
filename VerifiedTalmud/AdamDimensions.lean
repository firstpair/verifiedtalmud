import VerifiedTalmud.Catalog

namespace Talmud.AdamDimensions
open Catalog
set_option autoImplicit false

def measure (p : Person) (h e a b : Nat) := p=«rav» ∧ (a=h ∧ a=e ∧ b<a)

theorem identify (h e a b : Nat) (x : measure «rav» h e a b) : h=e ∧ h-b=e-b ∧ 0<e-b := by
  unfold measure at *
  grind

theorem possible (h e b : Nat) : (measure «rav» h e e b ↔ h=e ∧ b<e) ∧ (h≠e → ¬measure «rav» h e h b) := by
  unfold measure at *
  grind

end Talmud.AdamDimensions
