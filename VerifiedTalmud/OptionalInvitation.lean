import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OptionalInvitation
open Catalog

/- SOURCE: Berakhot 45a:10–12.
MODELING: The disagreement about a pair concerns permission rather than obligation. The anonymous pairing of Rav and Rabbi Yohanan does not assign the opinions. -/

def notRequired (required : Prop) := ¬required

def permissive (optionalCase : Prop) (allowed : Prop) := optionalCase ∧ allowed

def restrictive (optionalCase : Prop) (allowed : Prop) := optionalCase ∧ ¬allowed

def attribution10 : List String := ["אתמר", "שנים", "שאכלו", "כאחת", "פליגי", "רב", "ורבי", "יוחנן", "חד", "אמר", "אם", "רצו", "לזמן", "מזמנין", "וחד", "אמר", "אם", "רצו", "לזמן", "אין", "מזמנין"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution10.drop 5).take 1 = ["רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 6).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem insufficientNegative (required : Prop) (optionalCase : Prop) : (participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (notRequired required → optionalCase → permissive optionalCase True ∧ restrictive optionalCase False) := by
  refine ⟨by decide, ?_⟩
  unfold notRequired permissive restrictive at *
  grind

theorem hiddenAssumption (required : Prop) (optionalCase : Prop) (allowed : Prop) : (participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (notRequired required → optionalCase → ((allowed → required) ↔ restrictive optionalCase allowed)) := by
  refine ⟨by decide, ?_⟩
  unfold notRequired restrictive at *
  grind

end Talmud.OptionalInvitation
