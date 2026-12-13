import VerifiedTalmud.Catalog
/-! 20b:14–16. Track the scope of the final question, without assigning a ruling. The hands-only example is explicitly distinguished. Take the complement of the conjunction of whole-body impurity and proximity to sunset. -/
namespace Talmud.SanctificationSunsetQuestion
open Catalog

def paragraph14 : List String := ["איבעיא", "להו", "טומאה", "מהו", "שתועיל", "לקידוש", "ידים", "ורגלים", "אם", "תימצי", "לומר", "יציאה", "לא", "פסלה", "דגברא", "חזי", "אבל", "הכא", "דגברא", "לא", "חזי", "אסוחי", "מסח", "דעתיה", "או", "דלמא", "כיון", "דהדר", "חזי", "[דק", "ליה]", "ולא", "מסח", "דעתיה"]
def paragraph15 : List String := ["ת\"ש", "קידש", "ידיו", "ורגליו", "ונטמאו", "מטבילן", "ואין", "צריך", "לקדש"]
def paragraph16 : List String := ["נטמאו", "ידיו", "לא", "מיבעיא", "לן", "[כי", "מיבעיא", "לן]", "נטמא", "כל", "גופו", "כל", "גופו", "תיפוק", "לי", "כיון", "דבעי", "למעבד", "הערב", "שמש", "אסוחי", "מסח", "דעתיה", "כגון", "דאיטמי", "סמוך", "לשקיעת", "החמה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev immediateCase (whole nearSunset : Bool) := whole = true ∧ nearSunset = true

theorem textualCase (whole : Bool) :
    ((words.drop 43).take 5 = ["נטמאו", "ידיו", "לא", "מיבעיא", "לן"] ∧
     (words.drop 51).take 3 = ["נטמא", "כל", "גופו"] ∧
     (words.drop 68).take 3 = ["סמוך", "לשקיעת", "החמה"]) ∧
    ((immediateCase whole true ∧ ¬ immediateCase whole false) ↔ whole = true) := by
  refine ⟨by decide, ?_⟩
  cases whole <;> decide

theorem consequence (whole near : Bool) :
    ((words.drop 51).take 3 = ["נטמא", "כל", "גופו"] ∧
     (words.drop 66).take 5 = ["כגון", "דאיטמי", "סמוך", "לשקיעת", "החמה"]) ∧
    (¬ immediateCase whole near ↔ whole = false ∨ near = false) := by
  refine ⟨by decide, ?_⟩
  cases whole <;> cases near <;> decide

end Talmud.SanctificationSunsetQuestion
