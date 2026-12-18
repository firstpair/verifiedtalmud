import VerifiedTalmud.Catalog
/-! 6a:15–16. Atonement is by the blood. The flag says whether the positive commandment was violated before the animal was designated. Placing hands comes after designation. -/
namespace Talmud.PlacingHandsAndAtonement
open Catalog

def paragraph15 : List String := ["תא", "שמע", "(ויקרא", "א,", "ד)", "וסמך", "ונרצה", "וכי", "סמיכה", "מכפרת", "והלא", "אין", "כפרה", "אלא", "בדם", "שנאמר", "(ויקרא", "יז,", "יא)", "כי", "הדם", "הוא", "בנפש", "יכפר", "אלא", "מה", "תלמוד", "לומר", "וסמך", "ונרצה", "לכפר", "שאם", "עשאה", "לסמיכה", "שירי", "מצוה", "מעלה", "עליו", "הכתוב", "כאילו", "לא", "כיפר", "וכיפר"]
def paragraph16 : List String := ["מאי", "לאו", "דכיפר", "עשה", "דקודם", "הפרשה", "לא", "כיפר", "אעשה", "דסמיכה", "דהוה", "ליה", "עשה", "דלאחר", "הפרשה"]

def words : List String := paragraph15 ++ paragraph16
abbrev atoned2261 (beforeDesignation : Bool) := beforeDesignation

theorem textualCase  :
    ((words.drop 7).take 8 = ["וכי", "סמיכה", "מכפרת", "והלא", "אין", "כפרה", "אלא", "בדם"]) ∧
    (atoned2261 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 8 = ["דכיפר", "עשה", "דקודם", "הפרשה", "לא", "כיפר", "אעשה", "דסמיכה"]) ∧
    (atoned2261 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlacingHandsAndAtonement
