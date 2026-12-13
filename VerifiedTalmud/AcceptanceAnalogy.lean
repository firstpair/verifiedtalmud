import VerifiedTalmud.Catalog

namespace Talmud.AcceptanceAnalogy
open Catalog

/- SOURCE: Yevamot 48a:5–8.
MODELING: Pappa distinguishes an existing relation to commandments from a new acceptance. Test the baraita’s proposed distinction between two sources while keeping immersion separate. -/

def acceptanceAnalogy (p : Person) (acquired : Prop) (prior : Prop) (immersion : Prop) := p=«rav-pappa» ∧ (acquired ∧ ¬prior ∧ immersion)

theorem criterion (acquired : Prop) (immersion : Prop) : acceptanceAnalogy «rav-pappa» acquired False immersion ∧ ¬acceptanceAnalogy «rav-pappa» acquired True immersion ↔ acquired ∧ immersion := by
  unfold acceptanceAnalogy at *
  grind

theorem consequence : ¬acceptanceAnalogy «rav-pappa» True True False ∧ ¬acceptanceAnalogy «rav-pappa» True True True := by
  unfold acceptanceAnalogy at *
  grind

end Talmud.AcceptanceAnalogy
