import VerifiedTalmud.Catalog

namespace Talmud.ExilarchUsage
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:1:4.
MODELING: Test the inference that bringing the Torah implies personal distinction. Yose’s ancestral explanation for the exilarch is a competing sufficient ground. -/

def grounds (p : Person) (distinction : Prop) (ancestry : Prop) (custom : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (distinction → custom) ∧ (ancestry → custom)

theorem alternativeAccount (distinction : Prop) (ancestry : Prop) (custom : Prop) : ancestry → ¬distinction → (grounds «rebbi-yose-b-rebbu-abun» distinction ancestry custom ↔ custom) := by
  unfold grounds at *
  grind

theorem excludedInference (distinction : Prop) (ancestry : Prop) (custom : Prop) : grounds «rebbi-yose-b-rebbu-abun» distinction ancestry custom → (custom → distinction) → (ancestry → distinction) := by
  unfold grounds at *
  grind

end Talmud.ExilarchUsage
