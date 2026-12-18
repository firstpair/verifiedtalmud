import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImpurityCorrespondence
open Catalog

/- SOURCE: Nazir 56b:10–11.
MODELING: Keep the two directions of Joshua's rule through the omitted middle link. Compare two corpse-impurity cases under the same report. Entry denotes liability on entering. -/

def test (p : Person) (shaves : Prop) (entry : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (shaves → entry) ∧ (¬shaves → ¬entry)

def attribution10 : List String := ["אמרתי", "לו", "כלום", "אתה", "בקי", "ברבי", "יהושע", "בר", "ממל", "אמר", "לי", "הן", "כך", "אמר", "לי", "רבי", "יהושע", "בר", "ממל", "משום", "רבי", "יהושע", "כל", "טומאה", "מן", "המת", "שהנזיר", "מגלח", "עליה", "חייב", "עליה", "משום", "ביאת", "מקדש", "וכל", "טומאה", "מן", "המת", "שאין", "הנזיר", "מגלח", "עליה", "אין", "חייבין", "עליה", "משום", "ביאת", "מקדש", "הוי", "משום", "רבי", "יהושע", "בר", "ממל", "גמיר", "לה"]

def participant (p : Person) : Bool :=
  if p = «yehoshua-bar-memel» then decide ((attribution10.drop 14).take 6 = ["לי", "רבי", "יהושע", "בר", "ממל", "משום"]) else
  false

theorem recoveringTheCondition (shaves : Prop) (entry : Prop) : (participant «yehoshua-bar-memel» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» shaves entry → (entry → shaves) ∧ (¬entry → ¬shaves)) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

theorem identicalPartitions (shaves : Prop) (entry otherShaves otherEntry : Prop) : (participant «yehoshua-bar-memel» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» shaves entry → test «rabbi-yehoshua-b-hananyah» otherShaves otherEntry → ((entry ↔ otherEntry) ↔ (shaves ↔ otherShaves))) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

end Talmud.ImpurityCorrespondence
