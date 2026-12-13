import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDenial
open Catalog

/- SOURCE: Bava Kamma 105b:22–24.
MODELING: Rami bar Hama's challenge depends on disqualification by actual denial before the oath. Compare the defense that an evasion pending retrieval is not denial in this sense. Suspect is status before the oath. -/

def challenge (p : Person) (denial : Prop) (suspect : Prop) (oath : Prop) := p=«rami-b-hama» ∧ (denial → suspect) ∧ (oath → ¬suspect)

def reply (temporary : Prop) (denial : Prop) := temporary ↔ ¬denial

theorem requiredDefense (temporary : Prop) (denial : Prop) (suspect : Prop) (oath : Prop) : challenge «rami-b-hama» denial suspect oath → reply temporary denial → oath → temporary ∧ ¬suspect := by
  unfold challenge reply at *
  grind

theorem effectOfOathTiming (denial : Prop) (suspect : Prop) (oath : Prop) : challenge «rami-b-hama» denial suspect oath → denial → suspect ∧ ¬oath := by
  unfold challenge at *
  grind

end Talmud.TemporaryDenial
