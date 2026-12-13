import VerifiedTalmud.Catalog

namespace Talmud.StipulationMedium
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 7:7:3.
MODELING: Use only Judah ben Tema’s express direction from oral validity to written validity. The feasibility clause has a difficult reading and is not a premise here. -/

def transfer (p : Person) (oral : Prop) (written : Prop) := p=«yehudah-b-tema» ∧ (oral → written)

theorem failureDirection (oral : Prop) (written : Prop) : transfer «yehudah-b-tema» oral written → ¬written → ¬oral := by
  unfold transfer at *
  grind

theorem converseGap  : transfer «yehudah-b-tema» False True ∧ ¬transfer «yehudah-b-tema» True False := by
  unfold transfer at *
  grind

end Talmud.StipulationMedium
