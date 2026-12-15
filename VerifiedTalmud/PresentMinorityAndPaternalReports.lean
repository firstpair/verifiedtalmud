import VerifiedTalmud.Catalog
/-! 64a:2–4. Fix the reported events in childhood. True marks the betrothal and divorce report and false the captivity report. Compare credibility for captivity with a hypothetical test using the alternative power raised in the objection. -/
namespace Talmud.PresentMinorityAndPaternalReports
open Catalog

def paragraph2 : List String := ["מתני׳", "קדשתי", "את", "בתי", "קדשתיה", "וגרשתיה", "כשהיא", "קטנה", "והרי", "היא", "קטנה", "נאמן", "קדשתיה", "וגרשתיה", "כשהיא", "קטנה", "והרי", "היא", "גדולה", "אינו", "נאמן", "נשבית", "ופדיתיה", "בין", "שהיא", "קטנה", "בין", "שהיא", "גדולה", "אינו", "נאמן"]
def paragraph3 : List String := ["גמ׳", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "רישא", "בידיה", "סיפא", "לאו", "בידיה"]
def paragraph4 : List String := ["ולא", "והרי", "בידו", "להשיאה", "לחלל", "דקא", "פסלה", "מכהונה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev acceptedReport (stillMinor maritalAct : Bool) := stillMinor && maritalAct
abbrev broadPower (stillMinor otherRoute : Bool) := stillMinor && otherRoute

theorem textualCase (m : Bool) :
    ((words.drop 6).take 6 = ["כשהיא", "קטנה", "והרי", "היא", "קטנה", "נאמן"] ∧
     (words.drop 14).take 7 = ["כשהיא", "קטנה", "והרי", "היא", "גדולה", "אינו", "נאמן"]) ∧
    (acceptedReport true m ≠ acceptedReport false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m a : Bool) :
    ((words.drop 21).take 2 = ["נשבית", "ופדיתיה"] ∧
     (words.drop 44).take 7 = ["והרי", "בידו", "להשיאה", "לחלל", "דקא", "פסלה", "מכהונה"]) ∧
    (acceptedReport m false ≠ broadPower m a ↔ m = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.PresentMinorityAndPaternalReports
