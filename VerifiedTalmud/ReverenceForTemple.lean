import VerifiedTalmud.Catalog
/-! 6b:1–3. Commander. Not. -/
namespace Talmud.ReverenceForTemple
open Catalog

def paragraph1 : List String := ["לא", "משבת", "אתה", "מתיירא", "אלא", "ממי", "שהזהיר", "על", "השבת", "אף", "מורא", "האמורה", "במקדש", "לא", "ממקדש", "אתה", "מתיירא", "אלא", "ממי", "שהזהיר", "על", "המקדש"]
def paragraph2 : List String := ["ואי", "זו", "היא", "מורא", "מקדש", "לא", "יכנס", "אדם", "בהר", "הבית", "במקלו", "במנעלו", "בפונדתו", "ובאבק", "שעל", "גבי", "רגליו", "ולא", "יעשנו", "קפנדריא", "ורקיקה", "מק\"ו"]
def paragraph3 : List String := ["ואין", "לי", "אלא", "בזמן", "שבהמ\"ק", "קיים", "בזמן", "שאין", "בהמ\"ק", "קיים", "מנין", "ת\"ל", "(ויקרא", "יט,", "ל)", "את", "שבתותי", "תשמורו", "ומקדשי", "תיראו", "מה", "שמירה", "האמורה", "בשבת", "לעולם", "אף", "מורא", "האמורה", "במקדש", "לעולם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reverence5568 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 9 = ["לא", "ממקדש", "אתה", "מתיירא", "אלא", "ממי", "שהזהיר", "על", "המקדש"]) ∧
    (reverence5568 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["לא", "יכנס", "אדם", "בהר", "הבית", "במקלו"]) ∧
    (reverence5568 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReverenceForTemple
