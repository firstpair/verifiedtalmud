import VerifiedTalmud.Catalog

namespace Talmud.DeedRecovery
open Catalog

/- SOURCE: Bava Metzia 16b:9–10.
MODELING: Court instruments alone. Compare Rav Amram’s broad reading of the proof with Zeira’s restricted evidentiary scope. Exclusion from the proof does not imply refusal to return. -/

def covers (p : Person) (court : Prop) (repayable : Prop) :=
 (p=«rav-amram» ∧ (court)) ∨ (p=«rav-zera» ∧ (court ∧ ¬repayable))

theorem contrast (court : Prop) (repayable : Prop) : covers «rav-amram» court repayable ∧ ¬covers «rav-zera» court repayable ↔ court ∧ repayable := by
  have ne : «rav-amram» ≠ «rav-zera» := by decide
  unfold covers; grind

theorem intersection (court : Prop) (repayable : Prop) : covers «rav-amram» court repayable ∧ covers «rav-zera» court repayable ↔ court ∧ ¬repayable := by
  have ne : «rav-amram» ≠ «rav-zera» := by decide
  unfold covers; grind

end Talmud.DeedRecovery
