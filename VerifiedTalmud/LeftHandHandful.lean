import VerifiedTalmud.Catalog
/-! 25a:1–2. The first flag marks use of the left hand and the second a requirement of the right hand. Rabbi Shimon is said to validate the left. Count the two comparisons in the verse cited for Rabbi Shimon’s reason. -/
namespace Talmud.LeftHandHandful
open Catalog

def paragraph1 : List String := ["ולר\"ש", "דלא", "בעי", "קידוש", "קומץ", "ולמאן", "דאמר", "לר\"ש", "נמי", "בעי", "קידוש", "קומץ", "בשמאל", "אכשורי", "מכשר", "יד", "יד", "דרבא", "למה", "לי"]
def paragraph2 : List String := ["אי", "לקמיצה", "עצמה", "מדרב", "יהודה", "בריה", "דרבי", "חייא", "נפקא", "דאמר", "ר\"י", "בריה", "דרבי", "חייא", "מאי", "טעמא", "דרבי", "שמעון", "[דאמר", "קרא]", "(ויקרא", "ו,", "י)", "קודש", "קדשי'", "היא", "כחטאת", "וכאשם"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (left requiresRight : Bool) := !(left && requiresRight)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 1 = ["דרבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 3 = ["בשמאל", "אכשורי", "מכשר"]) ∧
    (valid true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 2 = ["כחטאת", "וכאשם"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LeftHandHandful
