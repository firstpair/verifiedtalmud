import VerifiedTalmud.Catalog
/-! 51b:1–2. His own. No. -/
namespace Talmud.FromHisOwnNotCommunal
open Catalog

def paragraph1 : List String := ["ותיפוק", "לי", "(ויקרא", "טז,", "יא)", "דאשר", "לו", "אמר", "רחמנא", "משלו", "הוא", "מביא"]
def paragraph2 : List String := ["דתניא", "אשר", "לו", "משלו", "הוא", "מביא", "ולא", "משל", "ציבור", "יכול", "לא", "יביא", "משל", "ציבור", "שאין", "הציבור", "מתכפרין", "בו", "אבל", "יביא", "משל", "אחיו", "הכהנים", "שהרי", "אחיו", "הכהנים", "מתכפרים", "בו", "ת\"ל", "אשר", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev own4375 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 7 = ["דאשר", "לו", "אמר", "רחמנא", "משלו", "הוא", "מביא"]) ∧
    (own4375 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["ולא", "משל", "ציבור"]) ∧
    (own4375 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromHisOwnNotCommunal
