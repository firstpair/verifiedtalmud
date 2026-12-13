import VerifiedTalmud.Catalog

namespace Talmud.DualRoleWitnesses
open Catalog

/- SOURCE: Kiddushin 43a:18.
MODELING: Nahman allows the same pair to act as agents and witnesses. Use inclusion-exclusion to count actual people in the two roles. -/

def pair (p : Person) (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) := p=«rav-nachman-b-yaakov» ∧ agents=2 ∧ witnesses=2 ∧ overlap≤2 ∧ people+overlap=agents+witnesses

theorem fullOverlap (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) : pair «rav-nachman-b-yaakov» agents witnesses overlap people → (people=2 ↔ overlap=2) := by
  unfold pair at *
  grind

theorem partialSharing (agents : Nat) (witnesses : Nat) (overlap : Nat) (people : Nat) : pair «rav-nachman-b-yaakov» agents witnesses overlap people → (people=3 ↔ overlap=1) := by
  unfold pair at *
  grind

end Talmud.DualRoleWitnesses
