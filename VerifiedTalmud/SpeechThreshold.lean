import VerifiedTalmud.Catalog

namespace Talmud.SpeechThreshold
open Catalog

/- SOURCE: Sanhedrin 61a:14–15.
MODELING: Rav Yosef’s second explanation. Distinguish solicitation alone from a case with subsequent conduct, restricted to speakers of the statement. -/

def meir (p : Person) (statement : Prop) := p=«rabbi-meir» ∧ statement

def judah (p : Person) (statement : Prop) (acted : Prop) := p=«rabbi-yehudah-b-ilai» ∧ statement ∧ acted

theorem caseOfDispute (statement : Prop) (acted : Prop) : meir «rabbi-meir» statement ∧ ¬judah «rabbi-yehudah-b-ilai» statement acted ↔ statement ∧ ¬acted := by
  unfold meir judah at *
  grind

theorem agreementBoundary (statement : Prop) (acted : Prop) : acted → (meir «rabbi-meir» statement ↔ judah «rabbi-yehudah-b-ilai» statement acted) := by
  unfold meir judah at *
  grind

end Talmud.SpeechThreshold
