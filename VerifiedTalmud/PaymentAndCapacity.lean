import VerifiedTalmud.Catalog

namespace Talmud.PaymentAndCapacity
open Catalog

/- SOURCE: Ketubot 46b:4–6.
MODELING: Compare the competence objection with Rav Yehuda's proposed payment assignment. Assume exclusivity of payment. Do not resolve subsequent objections. -/

def proposal (p : Person) (fatherPaid : Prop) := p=«rav-yehudah-b-yechezkel» ∧ fatherPaid

def challenge (competent : Prop) (fatherPaid : Prop) := competent → ¬fatherPaid

def link (fatherPaid : Prop) (fatherAccepts : Prop) := fatherAccepts → fatherPaid

theorem conflictingCases (competent : Prop) (fatherPaid : Prop) : proposal «rav-yehudah-b-yechezkel» fatherPaid → (¬challenge competent fatherPaid ↔ competent) := by
  unfold proposal challenge at *
  grind

theorem limitOnAcceptance (competent : Prop) (fatherPaid : Prop) (fatherAccepts : Prop) : link fatherPaid fatherAccepts → challenge competent fatherPaid → competent → ¬fatherAccepts := by
  unfold challenge link at *
  grind

end Talmud.PaymentAndCapacity
