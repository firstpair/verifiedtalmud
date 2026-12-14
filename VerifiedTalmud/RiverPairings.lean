import VerifiedTalmud.Catalog

namespace Talmud.RiverPairings
open Catalog

/- SOURCE: Moed Katan 25b:14.
MODELING: Model only the two pairs explicitly associated with rivers. Test how far an observation that omits the river’s identity distinguishes the reports. Do not infer simultaneity. -/

def banks (a b : Person) (tigris : Prop) := (a=«rabbah-b-nachmani» ∧ b=«rav-yosef-b-chiyya» ∧ ¬tigris) ∨ (a=abaye ∧ b=rava ∧ tigris)

theorem pairIdentified (a : Person) (b : Person) (t : Prop) : banks a b t → banks abaye rava t → a=abaye ∧ b=rava := by
  have h : abaye≠«rabbah-b-nachmani» := by decide
  unfold banks
  grind

theorem unspecifiedRiver  : banks «rabbah-b-nachmani» «rav-yosef-b-chiyya» False ∧ banks abaye rava True ∧ ¬∃ t : Prop, banks «rabbah-b-nachmani» «rav-yosef-b-chiyya» t ∧ banks abaye rava t := by
  have h : abaye≠«rabbah-b-nachmani» := by decide
  unfold banks
  grind

end Talmud.RiverPairings
