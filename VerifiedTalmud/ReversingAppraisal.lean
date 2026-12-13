import VerifiedTalmud.Catalog

namespace Talmud.ReversingAppraisal
open Catalog

/- SOURCE: Bava Metzia 35a:11–12.
MODELING: Interpret the Nehardean twelve-month rule inclusively. Assume the ordinary claim includes an offer to repay. Allow correction of an original error independently, distinguishing the incident from Amemar's wider rule. -/

def limited (months : Nat) (mistake : Prop) (repay : Prop) := mistake ∨ (repay ∧ months≤12)

def permanent (p : Person) (mistake : Prop) (repay : Prop) := p=«amemar» ∧ (mistake ∨ repay)

theorem pertinentEvidence (months : Nat) (mistake : Prop) (repay : Prop) : permanent «amemar» mistake repay ∧ ¬limited months mistake repay ↔ ¬mistake ∧ repay ∧ 13≤months := by
  unfold limited permanent at *
  grind

theorem errorMasksTiming (months : Nat) (mistake : Prop) (repay : Prop) : 12<months → (limited months mistake repay ↔ mistake) ∧ (permanent «amemar» False repay ↔ repay) := by
  unfold limited permanent at *
  grind

end Talmud.ReversingAppraisal
