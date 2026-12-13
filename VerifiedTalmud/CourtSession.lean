import VerifiedTalmud.Catalog

namespace Talmud.CourtSession
open Catalog

/- SOURCE: Rosh Hashanah 30a:6–13.
MODELING: Rav Huna’s qualification is read temporally for Jubilee, while Rosh Hashanah additionally requires presence. Zeira’s unresolved question contrasts continuing physical sitting and remaining official time. -/

def allowed (p : Person) (jubilee present session : Prop) :=
  p=«rav-huna» ∧ session ∧ (jubilee ∨ present)
def openCase (p : Person) (seated during : Prop) :=
  p=«rav-zera» ∧ ¬(seated ↔ during)

theorem gap (p s : Prop) : (allowed «rav-huna» True p s ∧ ¬allowed «rav-huna» False p s) ↔ s ∧ ¬p := by
  unfold allowed; grind

theorem sensitive (j p s t : Prop) : (¬(allowed «rav-huna» j p s ↔ allowed «rav-huna» j p t)) ↔ openCase «rav-zera» s t ∧ (j ∨ p) := by
  unfold allowed openCase at *
  grind

end Talmud.CourtSession
