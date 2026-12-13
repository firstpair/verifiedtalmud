import VerifiedTalmud.Catalog

namespace Talmud.AstrologerTwoExplanations
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:14.
MODELING: Use the story's explanations of the setback and deliverance as separate sufficient conditions within the narrative. No universal claims about conduct or divination. -/

def links (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) := (hesitation → fall) ∧ (trust → rescue)

theorem mixedResult (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) : links hesitation trust fall rescue → hesitation → trust → fall ∧ rescue ∧ ¬(rescue → ¬fall) := by
  unfold links at *
  grind

theorem asymmetricReconstruction (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) : fall → ¬rescue → links hesitation trust fall rescue → ¬trust ∧ links True False fall rescue ∧ links False False fall rescue := by
  unfold links at *
  grind

end Talmud.AstrologerTwoExplanations
