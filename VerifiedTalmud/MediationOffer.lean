import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MediationOffer
open Catalog
set_option autoImplicit false

def invitation (p : Person) (j c : Prop) := p=«rav-huna» ∧ (j ∧ c)

def attribution15 : List String := ["היכי", "דמי", "גמר", "דין", "אמר", "רב", "יהודה", "אמר", "רב", "איש", "פלוני", "אתה", "חייב", "איש", "פלוני", "אתה", "זכאי", "אמר", "רב", "הלכה", "כרבי", "יהושע", "בן", "קרחה", "איני", "והא", "רב", "הונא", "תלמידיה", "דרב", "הוה", "כי", "הוה", "אתו", "לקמיה", "דרב", "הונא", "אמר", "להו", "אי", "דינא", "בעיתו", "אי", "פשרה", "בעיתו", "מאי", "מצוה", "נמי", "דקאמר", "רבי", "יהושע", "בן", "קרחה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution15.drop 17).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((attribution15.drop 20).take 4 = ["כרבי", "יהושע", "בן", "קרחה"]) else
  false

theorem contrast (j c : Prop) (x : invitation «rav-huna» j c) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-korha» = true) ∧
    (¬(c → ¬j) ∧ ¬(j → ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold invitation at *
  grind

theorem choice (j c q : Prop) (x : invitation «rav-huna» j c) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-korha» = true) ∧
    ((q ∧ c ∨ ¬q ∧ j) ∧ ¬(q ∧ c ∧ (¬q ∧ j))) := by
  refine ⟨by decide, ?_⟩
  unfold invitation at *
  grind

end Talmud.MediationOffer
