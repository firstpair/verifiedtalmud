import VerifiedTalmud.Catalog

namespace Talmud.LaundryPondSpacing
open Catalog

/- SOURCE: Bava Batra 19a:2.
MODELING: Use common handbreadth units and a positive number per cubit. Compare Nahman's three handbreadths for soaking with four cubits for washing. -/

def soak (p : Person) (distance : Nat) := p=«rav-nachman-b-yaakov» ∧ 3≤distance

def wash (p : Person) (distance : Nat) (cubit : Nat) := p=«rav-nachman-b-yaakov» ∧ 4*cubit≤distance

theorem orderedThresholds (distance : Nat) (cubit : Nat) : 0<cubit → (wash «rav-nachman-b-yaakov» distance cubit → soak «rav-nachman-b-yaakov» distance) ∧ soak «rav-nachman-b-yaakov» 3 ∧ ¬wash «rav-nachman-b-yaakov» 3 cubit := by
  unfold soak wash at *
  grind

theorem changeOfUse (cubit : Nat) (extra : Nat) : 0<cubit → (wash «rav-nachman-b-yaakov» (3+extra) cubit ↔ 4*cubit-3≤extra) := by
  unfold wash at *
  grind

end Talmud.LaundryPondSpacing
