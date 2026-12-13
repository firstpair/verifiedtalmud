import VerifiedTalmud.Catalog

namespace Talmud.BoundedAnalogy
open Catalog

/- SOURCE: Yoma 68a:1–3.
MODELING: Pappa’s parallel relation limits the analogy from another rite. Compare a requirement explicitly transferred with a second feature blocked by the independent text. -/

def boundedAnalogy (p : Person) (first : Prop) (second : Prop) (exception : Prop) := p=«rav-pappa» ∧ (first ∧ (exception → ¬second))

theorem criterion (exception : Prop) : boundedAnalogy «rav-pappa» True True exception ↔ ¬exception := by
  unfold boundedAnalogy at *
  grind

theorem consequence : boundedAnalogy «rav-pappa» True True False ∧ boundedAnalogy «rav-pappa» True False False := by
  unfold boundedAnalogy at *
  grind

end Talmud.BoundedAnalogy
