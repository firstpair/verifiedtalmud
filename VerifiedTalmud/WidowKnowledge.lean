import VerifiedTalmud.Catalog

namespace Talmud.WidowKnowledge
open Catalog
set_option autoImplicit false

/- true represents the widow case. A false knowledge flag
   represents the unqualified marriage at issue, not an express condition. -/
def contract (p : Person) (widow known : Prop) :=
  (p = «rav-huna» ∧ (widow ∨ known)) ∨
  (p = «rav-yehudah-b-yechezkel» ∧ known)

theorem disagreement (w k : Prop) :
    contract «rav-huna» w k ∧ ¬contract «rav-yehudah-b-yechezkel» w k ↔ w ∧ ¬k := by
  have h : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [contract,h,Ne.symm h]
  grind

theorem positive_case (w : Prop) :
    contract «rav-huna» w True ∧ contract «rav-yehudah-b-yechezkel» w True := by
  simp [contract]

theorem test (p : Person) (listed : p = «rav-huna» ∨ p = «rav-yehudah-b-yechezkel») :
    ¬contract p True False ↔ p = «rav-yehudah-b-yechezkel» := by
  have h : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  rcases listed with rfl | rfl <;> simp [contract,h,Ne.symm h]

end Talmud.WidowKnowledge
