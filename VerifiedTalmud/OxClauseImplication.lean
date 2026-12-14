import VerifiedTalmud.Catalog

namespace Talmud.OxClauseImplication
open Catalog

/- SOURCE: Bava Kamma 49a:3–4.
MODELING: Specific denotes the case directed at the woman. Compare the explicit clause with its proposed exclusive reading. The Adda bar Ahava generation is left unresolved. -/

def written (specific : Prop) (exempted : Prop) := ¬specific → exempted

def exclusive (specific : Prop) (exempted : Prop) := ¬specific ↔ exempted

def response (exempted : Prop) := exempted

theorem compatibility (specific : Prop) (exempted : Prop) : response exempted → written specific exempted := by
  unfold written response at *
  grind

theorem addedRestriction (specific : Prop) (exempted : Prop) : written specific exempted ∧ ¬exclusive specific exempted ↔ specific ∧ exempted := by
  unfold written exclusive at *
  grind

end Talmud.OxClauseImplication
