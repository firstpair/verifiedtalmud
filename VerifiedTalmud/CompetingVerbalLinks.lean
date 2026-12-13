import VerifiedTalmud.Catalog

namespace Talmud.CompetingVerbalLinks
open Catalog

/- SOURCE: Bekhorot 32a:20–23.
MODELING: Represent the preference for an exact verbal match in the response. Selection refers only to the weaker link, supposing no other restriction in this comparison. -/

def weaker (identical : Prop) (similar : Prop) (selected : Prop) := selected ↔ similar ∧ ¬identical

def simple (similar : Prop) (selected : Prop) := selected ↔ similar

theorem effectOfPriority (identical : Prop) (similar : Prop) (selected : Prop) : weaker identical similar selected → (¬simple similar selected ↔ similar ∧ identical) := by
  unfold weaker simple at *
  grind

theorem reverseInferenceFromRejection (identical : Prop) (similar : Prop) (selected : Prop) : weaker identical similar selected → similar → (¬selected ↔ identical) := by
  unfold weaker at *
  grind

end Talmud.CompetingVerbalLinks
