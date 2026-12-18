import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CollectionAwareness
open Catalog

/- SOURCE: Horayot 3b:17–20.
MODELING: Test the objection to Simeon’s exemption through the two proposed ways a collection need not convey notice. Neither answer denies awareness by other means. -/

def objection (collection : Prop) (aware : Prop) := collection → aware

def qualified (p : Person) (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) := p=«shimon-bar-yochai» ∧ (collection ∧ ¬absent ∧ ¬unspecified → aware)

def attribution17 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "מ\"ט", "דר\"ש", "הואיל", "וברשות", "ב\"ד", "הוא", "עושה", "איכא", "דאמרי", "אמר", "רב", "יהודה", "אמר", "רב", "אומר", "היה", "ר\"ש", "כל", "הוראה", "שיצאה", "ברוב", "צבור", "יחיד", "העושה", "אותה", "פטור", "לפי", "שלא", "ניתנה", "הוראה", "אלא", "להבחין", "בין", "שוגג", "למזיד"]
def attribution18 : List String := ["מיתיבי", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים", "בתחלה", "גובין", "עליהן", "דברי", "ר\"ש", "ר'", "יהודה", "אומר", "מתרומת", "הלשכה", "הן", "באין", "אמאי", "כיון", "דגבי", "להו", "הוי", "ליה", "הודע"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution17.drop 3).take 4 = ["יהודה", "אמר", "רב", "מ\"ט"]) else
  if p = «rav» then decide ((attribution17.drop 4).take 3 = ["אמר", "רב", "מ\"ט"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution18.drop 14).take 2 = ["ר'", "יהודה"]) else
  false

theorem twoReplies (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (collection → ¬aware → (qualified «shimon-bar-yochai» collection absent unspecified aware ↔ absent ∨ unspecified)) := by
  refine ⟨by decide, ?_⟩
  unfold qualified at *
  grind

theorem remainingCase (collection : Prop) (absent : Prop) (unspecified : Prop) (aware : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬absent → ¬unspecified → (qualified «shimon-bar-yochai» collection absent unspecified aware ↔ objection collection aware)) := by
  refine ⟨by decide, ?_⟩
  unfold objection qualified at *
  grind

end Talmud.CollectionAwareness
