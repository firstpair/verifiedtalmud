import VerifiedTalmud.Catalog

namespace Talmud.ContractAmounts
open Catalog

/- SOURCE: Ketubot 10b:8.
MODELING: Restrict to ordinary widowhood after marriage and the stated status changes while still betrothed. Use a maneh as one hundred dinars. Distinguish the amount from availability of the associated claim. -/

def amounts (amount : Nat) (ordinaryWidow : Prop) (betrothalOnly : Prop) := (ordinaryWidow → amount=100) ∧ (betrothalOnly → amount=200)

theorem incompatibleClasses (amount : Nat) (ordinaryWidow : Prop) (betrothalOnly : Prop) : amounts amount ordinaryWidow betrothalOnly → ¬(ordinaryWidow ∧ betrothalOnly) := by
  unfold amounts at *
  grind

theorem recoveringStatus (amount : Nat) (ordinaryWidow : Prop) (betrothalOnly : Prop) : amounts amount ordinaryWidow betrothalOnly → ordinaryWidow ∨ betrothalOnly → (amount>100 ↔ betrothalOnly ∧ amount=2*100) := by
  unfold amounts at *
  grind

end Talmud.ContractAmounts
