import VerifiedTalmud.Catalog

namespace Talmud.StrangerContinuity
open Catalog

/- SOURCE: Keritot 6b:27.
MODELING: Use Rav Yosef’s distinction for already anointed officials. Continuous means stranger throughout, thus at both endpoints. -/

def meir (p : Person) (now : Prop) := p=«rabbi-meir» ∧ now

def judah (p : Person) (continuous : Prop) := p=«rabbi-yehudah-b-ilai» ∧ continuous

def bridge (earlier : Prop) (now : Prop) (continuous : Prop) := continuous → earlier ∧ now

theorem disputedOfficials (earlier : Prop) (now : Prop) (continuous : Prop) : bridge earlier now continuous → now → ¬earlier → meir «rabbi-meir» now ∧ ¬judah «rabbi-yehudah-b-ilai» continuous := by
  unfold meir judah bridge at *
  grind

theorem evidenceOfPastStatus (earlier : Prop) (now : Prop) (continuous : Prop) : bridge earlier now continuous → judah «rabbi-yehudah-b-ilai» continuous → meir «rabbi-meir» now ∧ earlier := by
  unfold meir judah bridge at *
  grind

end Talmud.StrangerContinuity
