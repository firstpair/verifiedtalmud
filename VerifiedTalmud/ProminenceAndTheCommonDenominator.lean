import VerifiedTalmud.Catalog
/-! 66a:12–16. Model only direct coverage through the offices of judge or ruler. Both candidates include prominent members. Vary the hypothesis that prominence is necessary, preserving the objection. -/
namespace Talmud.ProminenceAndTheCommonDenominator
open Catalog

def paragraph12 : List String := ["עונש", "שמענו", "אזהרה", "מניין", "ת\"ל", "(שמות", "כב,", "כז)", "אלהים", "לא", "תקלל", "וגו'", "אם", "היה", "אביו", "דיין", "הרי", "הוא", "בכלל", "אלהים", "לא", "תקלל", "ואם", "היה", "אביו", "נשיא", "הרי", "הוא", "בכלל", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור"]
def paragraph13 : List String := ["אינו", "לא", "דיין", "ולא", "נשיא", "מניין", "אמרת", "הרי", "אתה", "דן", "בנין", "אב", "משניהן", "לא", "ראי", "נשיא", "כראי", "דיין", "ולא", "ראי", "דיין", "כראי", "נשיא"]
def paragraph14 : List String := ["לא", "ראי", "דיין", "כראי", "נשיא", "שהרי", "דיין", "אתה", "מצווה", "על", "הוראתו", "כראי", "נשיא", "שאי", "אתה", "מצווה", "על", "הוראתו", "ולא", "ראי", "נשיא", "כראי", "דיין", "שהנשיא", "אתה", "מצווה", "על", "המראתו", "כראי", "דיין", "שאי", "אתה", "מצווה", "על", "המראתו"]
def paragraph15 : List String := ["הצד", "השוה", "שבהם", "שהן", "בעמך", "ואתה", "מוזהר", "על", "קללתן", "אף", "אני", "אביא", "אביך", "שבעמך", "ואתה", "מוזהר", "על", "קללתו"]
def paragraph16 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "גדולתן", "גרמה", "להן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev direct (judge ruler : Bool) := judge || ruler
abbrev extension (member prominent requireRank : Bool) := member && (!requireRank || prominent)

theorem textualCase (j r : Bool) :
    ((words.drop 12).take 4 = ["אם", "היה", "אביו", "דיין"] ∧
     (words.drop 22).take 4 = ["ואם", "היה", "אביו", "נשיא"] ∧
     (words.drop 36).take 6 = ["אינו", "לא", "דיין", "ולא", "נשיא", "מניין"]) ∧
    (direct j r = false ↔ j = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases r <;> decide

theorem consequence (h : Bool) :
    ((words.drop 94).take 5 = ["הצד", "השוה", "שבהם", "שהן", "בעמך"] ∧
     (words.drop 116).take 4 = ["שכן", "גדולתן", "גרמה", "להן"]) ∧
    (extension true true h = true ∧ extension true false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ProminenceAndTheCommonDenominator
