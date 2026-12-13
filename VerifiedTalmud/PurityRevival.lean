import VerifiedTalmud.Catalog

namespace Talmud.PurityRevival
open Catalog

/- SOURCE: Bekhorot 23a:1–2.
MODELING: Abaye tests the analogy from Ulla’s impure addition to a pure addition. A bridge here means precisely that the two triggers have the same effect. -/

def fits (p : Person) (impure pure bridge : Prop) := p=abaye ∧ impure ∧ (bridge → (impure ↔ pure))

theorem counter (b : Prop) : fits abaye True False b ↔ ¬b := by
  unfold fits at *
  grind

theorem necessity (b : Prop) : (∀ i p, fits abaye i p b → p) ↔ b := by
  constructor
  · intro h; exact Classical.byContradiction (fun hn => h True False ((counter b).2 hn))
  · unfold fits; grind

end Talmud.PurityRevival
