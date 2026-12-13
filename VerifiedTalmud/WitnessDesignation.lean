import VerifiedTalmud.Catalog
/-! 29b:4–5. Assume the acknowledgment was made. Compare the debtor’s own designation with responses to the creditor’s designation. -/
namespace Talmud.WitnessDesignation
open Catalog

inductive Case where | debtor | silent | objects deriving DecidableEq
def effect (report issuer : Person) (c : Case) :=
  report = «rav-yehudah-b-yechezkel» ∧ issuer = «rav» ∧ c ≠ .objects
theorem accepted (c : Case) : effect «rav-yehudah-b-yechezkel» «rav» c ↔ c = .debtor ∨ c = .silent := by
  cases c <;> simp [effect]
theorem distinct (c : Case) : (effect «rav-yehudah-b-yechezkel» «rav» .debtor ∧ ¬ effect «rav-yehudah-b-yechezkel» «rav» c) ↔ c = .objects := by
  cases c <;> simp [effect]

end Talmud.WitnessDesignation
