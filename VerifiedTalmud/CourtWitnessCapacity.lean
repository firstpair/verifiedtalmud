import VerifiedTalmud.Catalog

namespace Talmud.CourtWitnessCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:9:16–17.
MODELING: Track the two exclusions from the reported liability. Payment means testimony capable of compelling payment. Private acceptance of one witness does not alter Torah competence. -/

def privateTest (accepted : Prop) (court : Prop) (payment : Prop) := accepted ∧ court ∧ payment

def publicTest (single : Prop) (court : Prop) (payment : Prop) := ¬single ∧ court ∧ payment

theorem insufficientStipulation (accepted : Prop) (single : Prop) (court : Prop) (payment : Prop) : single → accepted → (¬(privateTest accepted court payment ↔ publicTest single court payment) ↔ court ∧ payment) := by
  unfold privateTest publicTest at *
  grind

theorem independentExclusions (accepted : Prop) (single : Prop) (court : Prop) (payment : Prop) : ¬court ∨ ¬payment → ¬privateTest accepted court payment ∧ ¬publicTest single court payment := by
  unfold privateTest publicTest at *
  grind

end Talmud.CourtWitnessCapacity
