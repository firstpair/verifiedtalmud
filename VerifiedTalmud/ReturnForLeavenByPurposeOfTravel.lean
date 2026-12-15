import VerifiedTalmud.Catalog
/-! 49a:3–4. Time means enough to return, remove the leaven and resume the mitzva. Assume the conditions for nullification. Treat the journey categories as exclusive. Rescue calls for nullification and voluntary travel for immediate return. -/
namespace Talmud.ReturnForLeavenByPurposeOfTravel
open Catalog

def paragraph3 : List String := ["מתני׳", "ההולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "ולאכול", "סעודת", "אירוסין", "בבית", "חמיו", "ונזכר", "שיש", "לו", "חמץ", "בתוך", "ביתו", "אם", "יכול", "לחזור", "ולבער", "ולחזור", "למצותו", "יחזור", "ויבער", "ואם", "לאו", "מבטלו", "בלבו"]
def paragraph4 : List String := ["להציל", "מן", "הנכרים", "ומן", "הנהר", "ומן", "הלסטים", "ומן", "הדליקה", "ומן", "המפולת", "יבטל", "בלבו", "ולשבות", "שביתת", "הרשות", "יחזור", "מיד"]

def words : List String := paragraph3 ++ paragraph4
abbrev returnHome (rescue voluntary time : Bool) := !rescue && (voluntary || time)

theorem textualCase (t : Bool) :
    ((words.drop 19).take 12 = ["אם", "יכול", "לחזור", "ולבער", "ולחזור", "למצותו", "יחזור", "ויבער", "ואם", "לאו", "מבטלו", "בלבו"]) ∧
    (returnHome false false t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 34).take 10 = ["ומן", "הנהר", "ומן", "הלסטים", "ומן", "הדליקה", "ומן", "המפולת", "יבטל", "בלבו"] ∧
     (words.drop 44).take 5 = ["ולשבות", "שביתת", "הרשות", "יחזור", "מיד"]) ∧
    (returnHome true false t = false ∧ returnHome false true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReturnForLeavenByPurposeOfTravel
