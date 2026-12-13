import VerifiedTalmud.Catalog

namespace Talmud.IntendedWritingDispute
open Catalog

/- SOURCE: Ketubot 102b:9.
MODELING: Restrict to the writing requirements at issue in the dispute. Compare Rabbah's treatment of a document written for her without her knowledge with Pappa's stricter position. Other formalities are assumed. -/

def intent (p : Person) (forHer : Prop) := p=«rabbah-b-nachmani» ∧ forHer

def consented (p : Person) (forHer : Prop) (consent : Prop) := p=«rav-pappa» ∧ forHer ∧ consent

theorem disputedDocument (forHer : Prop) (consent : Prop) : intent «rabbah-b-nachmani» forHer ∧ ¬consented «rav-pappa» forHer consent ↔ forHer ∧ ¬consent := by
  unfold intent consented at *
  grind

theorem consentAlone (forHer : Prop) : ¬(consented «rav-pappa» forHer True ↔ consented «rav-pappa» forHer False) ↔ intent «rabbah-b-nachmani» forHer := by
  unfold intent consented at *
  grind

end Talmud.IntendedWritingDispute
