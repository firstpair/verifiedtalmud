import VerifiedTalmud.Catalog

namespace Talmud.FestivalIncident
open Catalog

/- SOURCE: Ketubot 7a:4.
MODELING: Contrast Judah’s actual ruling with Pappi’s report from Rava. Parallel expresses the proposed parity of these days for this ruling only. -/

def event (p : Person) (festival : Prop) := p=«rav-yehudah-b-yechezkel» ∧ festival

def reading (p : Person) (festival : Prop) (sabbath : Prop) (parallel : Prop) := p=rava ∧ (parallel → (festival ↔ sabbath))

theorem unsupportedRestriction (festival : Prop) (sabbath : Prop) (parallel : Prop) : event «rav-yehudah-b-yechezkel» festival → reading rava festival sabbath parallel → parallel → sabbath := by
  unfold event reading at *
  grind

theorem costOfDistinction (festival : Prop) (sabbath : Prop) (parallel : Prop) : event «rav-yehudah-b-yechezkel» festival → ¬sabbath → (reading rava festival sabbath parallel ↔ ¬parallel) := by
  unfold event reading at *
  grind

end Talmud.FestivalIncident
