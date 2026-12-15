import VerifiedTalmud.Catalog
/-! 92a:14. Fix betrothal alone during the existing marriage. The later suitor never acquired husband status. Assume an otherwise qualifying divorce document and isolate the condition in the cited phrase. -/
namespace Talmud.TheSecondDocumentAfterMistakenBetrothal
open Catalog

def words : List String := ["אמרו", "לה", "מת", "בעליך", "ונתקדשה", "ואחר", "כך", "בא", "בעלה", "מותרת", "לחזור", "לו", "אע\"פ", "שנתן", "לה", "אחרון", "גט", "לא", "פסלה", "מן", "הכהונה", "את", "זו", "דרש", "רבי", "אלעזר", "בן", "מתיא", "(ויקרא", "כא,", "ז)", "ואשה", "גרושה", "מאישה", "ולא", "מאיש", "שאינו", "אישה:"]

abbrev disqualifies (husband document : Bool) := husband && document
abbrev interpreter := «rebbi-eleazar-b-matthias»

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-matthias» then decide ((words.drop 24).take 4 = ["רבי", "אלעזר", "בן", "מתיא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 4).take 8 = ["ונתקדשה", "ואחר", "כך", "בא", "בעלה", "מותרת", "לחזור", "לו"] ∧
     (words.drop 12).take 9 = ["אע\"פ", "שנתן", "לה", "אחרון", "גט", "לא", "פסלה", "מן", "הכהונה"]) ∧
    (disqualifies false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 21).take 7 = ["את", "זו", "דרש", "רבי", "אלעזר", "בן", "מתיא"] ∧
     (words.drop 31).take 7 = ["ואשה", "גרושה", "מאישה", "ולא", "מאיש", "שאינו", "אישה:"]) ∧
    (interpreter = «rebbi-eleazar-b-matthias» ∧ (disqualifies true d ≠ disqualifies false d ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheSecondDocumentAfterMistakenBetrothal
