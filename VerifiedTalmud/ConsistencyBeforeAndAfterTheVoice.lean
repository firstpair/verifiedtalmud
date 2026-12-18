import VerifiedTalmud.Catalog
/-! 6b:12–15. Use true for the school of Hillel and false for the school of Shammai. Consider two linked rulings where the schools reverse their relative strictness. Apply the first chronological answer. Only the first answer imposes this chronology. The next proposal places both statements after the announcement and is left open here. -/
namespace Talmud.ConsistencyBeforeAndAfterTheVoice
open Catalog

def paragraph12 : List String := ["ומי", "עבדינן", "כתרי", "חומרי", "והא", "תניא", "לעולם", "הלכה", "כבית", "הלל", "והרוצה", "לעשות", "כדברי", "בית", "שמאי", "עושה", "כדברי", "בית", "הלל", "עושה", "מקולי", "ב\"ש", "ומקולי", "ב\"ה", "רשע", "מחומרי", "ב\"ש", "ומחומרי", "ב\"ה", "עליו", "הכתוב", "אומר", "(קהלת", "ב,", "יד)", "הכסיל", "בחשך", "הולך", "אלא", "אי", "כב\"ש", "כקוליהון", "וכחומריהון", "אי", "כב\"ה", "כקוליהון", "וכחומריהון"]
def paragraph13 : List String := ["הא", "גופא", "קשיא", "אמרת", "לעולם", "הלכה", "כב\"ה", "והדר", "אמרת", "הרוצה", "לעשות", "כדברי", "ב\"ש", "עושה"]
def paragraph14 : List String := ["ל\"ק", "כאן", "קודם", "בת", "קול", "כאן", "לאחר", "ב\"ק"]
def paragraph15 : List String := ["ואיבעית", "אימא", "הא", "והא", "לאחר", "בת", "קול"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev follows1932 (after first second : Bool) := (first == second) && (!after || first)

theorem textualCase (a b : Bool) :
    ((words.drop 39).take 4 = ["אי", "כב\"ש", "כקוליהון", "וכחומריהון"] ∧
     (words.drop 43).take 4 = ["אי", "כב\"ה", "כקוליהון", "וכחומריהון"]) ∧
    (follows1932 false a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 62).take 7 = ["כאן", "קודם", "בת", "קול", "כאן", "לאחר", "ב\"ק"] ∧
     (words.drop 69).take 7 = ["ואיבעית", "אימא", "הא", "והא", "לאחר", "בת", "קול"]) ∧
    (follows1932 false a b ≠ follows1932 true a b ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ConsistencyBeforeAndAfterTheVoice
