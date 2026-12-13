import VerifiedTalmud.Catalog

namespace Talmud.OptionalInvitation
open Catalog

/- SOURCE: Berakhot 45a:10–12.
MODELING: The disagreement about a pair concerns permission rather than obligation. The anonymous pairing of Rav and Rabbi Yohanan does not assign the opinions. -/

def notRequired (required : Prop) := ¬required

def permissive (optionalCase : Prop) (allowed : Prop) := optionalCase ∧ allowed

def restrictive (optionalCase : Prop) (allowed : Prop) := optionalCase ∧ ¬allowed

theorem insufficientNegative (required : Prop) (optionalCase : Prop) : notRequired required → optionalCase → permissive optionalCase True ∧ restrictive optionalCase False := by
  unfold notRequired permissive restrictive at *
  grind

theorem hiddenAssumption (required : Prop) (optionalCase : Prop) (allowed : Prop) : notRequired required → optionalCase → ((allowed → required) ↔ restrictive optionalCase allowed) := by
  unfold notRequired restrictive at *
  grind

end Talmud.OptionalInvitation
