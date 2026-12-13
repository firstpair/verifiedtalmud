import VerifiedTalmud.Catalog

namespace Talmud.OpeningAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:6:3.
MODELING: Rav Isaac bar Rav Meshirshia’s comparison faces a no-purpose proviso. Parallel assumes the permission is justified specifically by this analogy. -/

def transfer (p : Person) (opening : Prop) (permitted : Prop) (parallel : Prop) := p=«rav-yitzhak-b-rav-mesharshiyya» ∧ (parallel ∧ permitted → ¬opening)

theorem rebuttal (opening : Prop) (permitted : Prop) (parallel : Prop) : transfer «rav-yitzhak-b-rav-mesharshiyya» opening permitted parallel → opening → permitted → ¬parallel := by
  unfold transfer at *
  grind

theorem limitedConclusion (opening : Prop) (permitted : Prop) (parallel : Prop) : opening → (transfer «rav-yitzhak-b-rav-mesharshiyya» opening permitted parallel ↔ ¬permitted ∨ ¬parallel) := by
  unfold transfer at *
  grind

end Talmud.OpeningAnalogy
