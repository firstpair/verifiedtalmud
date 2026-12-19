import VerifiedTalmud.Catalog
/-! 111a:11–12. Begin and end with El. Sorcery. -/
namespace Talmud.PassingBetweenTwo
open Catalog

def paragraph11 : List String := ["הני", "בי", "תרי", "דמצעא", "להו", "אשה", "נדה", "אם", "תחלת", "נדתה", "היא", "הורגת", "א'", "מהן", "אם", "סוף", "נדתה", "היא", "מריבה", "עושה", "ביניהן", "מאי", "תקנתיה", "נפתח", "באל", "ונפסיק", "באל"]
def paragraph12 : List String := ["הני", "תרי", "נשי", "דיתבן", "בפרשת", "דרכים", "חדא", "בהאי", "גיסא", "דשבילא", "וחדא", "באידך", "גיסא", "ומכוונן", "אפייהו", "להדדי", "ודאי", "בכשפים", "עסיקן", "מאי", "תקנתיה", "אי", "איכא", "דירכא", "אחרינא", "ליזיל", "בה", "ואי", "ליכא", "דירכא", "אחרינא", "אי", "איכא", "איניש", "אחרינא", "בהדיה", "נינקטו", "לידייהו", "בהדי", "הדדי", "וניחלפו", "ואי", "ליכא", "איניש", "אחרינא", "נימא", "הכי", "אגרת", "אזלת", "אסיא", "בלוסיא", "מתקטלא", "בחיק", "קבל"]

def words : List String := paragraph11 ++ paragraph12
abbrev remedy4639 : Bool := true

theorem textualCase  :
    ((words.drop 23).take 4 = ["נפתח", "באל", "ונפסיק", "באל"]) ∧
    (remedy4639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 3 = ["ודאי", "בכשפים", "עסיקן"]) ∧
    (remedy4639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassingBetweenTwo
