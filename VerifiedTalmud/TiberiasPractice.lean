import VerifiedTalmud.Catalog

namespace Talmud.TiberiasPractice
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:10:1.
MODELING: Model the reversed accounts of Rabban Gamliel's intervention in Tiberias. Earlier and later are permission before and after the elders' visit. Preserve both reports. -/

def restriction (p : Person) (earlier : Prop) (later : Prop) := p=«rabban-gamliel» ∧ earlier ∧ ¬later

def permission (p : Person) (earlier : Prop) (later : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬earlier ∧ later

theorem commonHistoricalCore (earlier : Prop) (later : Prop) : restriction «rabban-gamliel» earlier later ∨ permission «rabbi-yose-b-chalafta» earlier later ↔ ¬(earlier ↔ later) := by
  unfold restriction permission at *
  grind

theorem recoveringAnAttribution (earlier : Prop) (later : Prop) : ¬(earlier ↔ later) → (later ↔ permission «rabbi-yose-b-chalafta» earlier later ∧ ¬restriction «rabban-gamliel» earlier later) := by
  unfold restriction permission at *
  grind

end Talmud.TiberiasPractice
