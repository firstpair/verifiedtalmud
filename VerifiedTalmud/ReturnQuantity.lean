import VerifiedTalmud.Catalog

namespace Talmud.ReturnQuantity
open Catalog

/- SOURCE: Pesachim 50a:2.
MODELING: Nathan’s disputed return criterion gives each material its own two-egg threshold. Compare independent tests to hypothetical pooling in common units. -/

def returnQuantity (p : Person) (a : Nat) (b : Nat) (egg : Nat) := p=«rabbi-natan-habavli» ∧ (2*egg≤a ∨ 2*egg≤b)

theorem criterion (a : Nat) (b : Nat) (egg : Nat) : 2*egg≤a+b ∧ ¬returnQuantity «rabbi-natan-habavli» a b egg ↔ a<2*egg ∧ b<2*egg ∧ 2*egg≤a+b := by
  unfold returnQuantity at *
  grind

theorem consequence (egg : Nat) : 2*egg≤egg+egg ∧ ¬returnQuantity «rabbi-natan-habavli» egg egg egg ↔ 0<egg := by
  unfold returnQuantity at *
  grind

end Talmud.ReturnQuantity
