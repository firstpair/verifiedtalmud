import VerifiedTalmud.Catalog

namespace Talmud.DisclosurePairs
open Catalog

/- SOURCE: Yoma 9b:12.
MODELING: Yohanan’s two historical descriptions only. No general causal rule or numerical date inferred. -/

def portrait (p : Person) (earlier : Prop) (sinShown : Prop) (endShown : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (earlier ↔ sinShown) ∧ (earlier ↔ endShown)

theorem noSplitDisclosure (earlier : Prop) (sinShown : Prop) (endShown : Prop) : portrait «rabbi-yochanan-b-napacha» earlier sinShown endShown → (sinShown ↔ endShown) := by
  unfold portrait at *
  grind

theorem recoverEra (earlier : Prop) (sinShown : Prop) (endShown : Prop) (later : Prop) : portrait «rabbi-yochanan-b-napacha» earlier sinShown endShown → portrait «rabbi-yochanan-b-napacha» later (¬sinShown) endShown → False := by
  unfold portrait at *
  grind

end Talmud.DisclosurePairs
