import VerifiedTalmud.Catalog

namespace Talmud.LampAddition
open Catalog
set_option autoImplicit false

def addOil (p : Person) (b s t : Nat) := p=«rabbi-yonatan-b-akhmai» ∧ (0<b ∧ 0<s ∧ b+s=t)

theorem components (b s t : Nat) (h : addOil «rabbi-yonatan-b-akhmai» b s t) : b<t ∧ s<t ∧ s=t-b := by
  unfold addOil at *
  grind

theorem proportion (b s t : Nat) (x : addOil «rabbi-yonatan-b-akhmai» b s t) : (b+b<t ↔ b<s) ∧ (t=b+b ↔ b=s) := by
  unfold addOil at *
  grind

end Talmud.LampAddition
