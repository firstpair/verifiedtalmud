import VerifiedTalmud.Catalog
/-! 22a:1. Two similar ones count once; the flag says whether the list was signed. It was not signed by Mar son of Ravna. -/
namespace Talmud.NotSignedByMarSonOfRavna
open Catalog

def words : List String := ["הנך", "תרתי", "דדמיין", "להדדי", "כחדא", "חשיב", "להו", "והא", "שיתסרי", "והא", "מכל", "מקום", "לדידי", "חזיין", "לן", "דכתיבן", "לאיסורא", "אמר", "ליה", "וליטעמיך", "אי", "הוה", "כתיב", "להיתירא", "מי", "הוות", "סמכת", "עלייהו", "דמר", "בריה", "דרבנא", "מי", "חתים", "עלייהו", "השתא", "נמי", "דכתיב", "לאיסורא", "לאו", "מר", "בריה", "דרבנא", "חתים", "עלייהו"]

abbrev authoritative2934 (signed : Bool) : Bool := signed

theorem textualCase  :
    ((words.drop 0).take 7 = ["הנך", "תרתי", "דדמיין", "להדדי", "כחדא", "חשיב", "להו"]) ∧
    (authoritative2934 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 6 = ["לאו", "מר", "בריה", "דרבנא", "חתים", "עלייהו"]) ∧
    (authoritative2934 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotSignedByMarSonOfRavna
