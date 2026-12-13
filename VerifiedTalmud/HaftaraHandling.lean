import VerifiedTalmud.Catalog

namespace Talmud.HaftaraHandling
open Catalog

/- SOURCE: Gittin 60a:4–5.
MODELING: Mar bar Rav Ashi’s inference from inability to read. The conclusion permitting both rejects premise and result, leaving the conditional alone unrefuted. -/

def inference (p : Person) (reading : Prop) (handling : Prop) := p=«mar-b-rav-ashi» ∧ (¬reading → ¬handling)

theorem contrapositive (reading : Prop) (handling : Prop) : inference «mar-b-rav-ashi» reading handling → handling → reading := by
  unfold inference at *
  grind

theorem conclusionCompatible  : inference «mar-b-rav-ashi» True True ∧ ¬inference «mar-b-rav-ashi» False True := by
  unfold inference at *
  grind

end Talmud.HaftaraHandling
