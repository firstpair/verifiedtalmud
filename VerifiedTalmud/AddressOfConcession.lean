import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AddressOfConcession
open Catalog

/- SOURCE: Ketubot 16a:5–6.
MODELING: Assume one referent for Joshua's concession and accept the proposed local inference conditionally. Test the alternative earlier referent. -/

def referent (p : Person) (here : Prop) (previous : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (here ↔ ¬previous)

def inference (here : Prop) (gamliel : Prop) := here → gamliel

def attribution5 : List String := ["והכי", "נמי", "מסתברא", "מדקתני", "ומודה", "רבי", "יהושע", "אי", "אמרת", "בשלמא", "איירי", "ר\"ג", "במודה", "שפיר", "אלא", "אי", "אמרת", "לא", "איירי", "ר\"ג", "במודה", "רבי", "יהושע", "למאן", "מודה"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution5.drop 10).take 4 = ["איירי", "ר\"ג", "במודה", "שפיר"]) else
  false

theorem pressureOnReference (here : Prop) (previous : Prop) (gamliel : Prop) : (participant «rabban-gamliel» = true) ∧
    (referent «rabbi-yehoshua-b-hananyah» here previous → inference here gamliel → ¬gamliel → previous) := by
  refine ⟨by decide, ?_⟩
  unfold referent inference at *
  grind

theorem earlierReferentLeavesRoom (here : Prop) (previous : Prop) : (participant «rabban-gamliel» = true) ∧
    (referent «rabbi-yehoshua-b-hananyah» here previous → previous → inference here True ∧ inference here False) := by
  refine ⟨by decide, ?_⟩
  unfold referent inference at *
  grind

end Talmud.AddressOfConcession
