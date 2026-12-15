import VerifiedTalmud.Catalog
/-! 46a:18–19. Distinguish a yoke placed on the heifer from other equipment. Vary whether work occurred. Compare the yoke-only objection with the baraita’s inclusion of actual labor by other means. -/
namespace Talmud.APlacedYokeAndOtherLabor
open Catalog

def paragraph18 : List String := ["ותניא", "נמי", "גבי", "עגלה", "כי", "האי", "גוונא", "עול", "אין", "לי", "אלא", "עול", "שאר", "עבודות", "מנין", "ת\"ל", "(דברים", "כא,", "ג)", "אשר", "לא", "עובד", "בה", "מ\"מ", "א\"כ", "מה", "ת\"ל", "עול", "עול", "פוסל", "בין", "בשעת", "עבודה", "בין", "שלא", "בשעת", "עבודה", "שאר", "עבודות", "אין", "פוסלות", "אלא", "בשעת", "עבודה"]
def paragraph19 : List String := ["ואימא", "אשר", "לא", "עובד", "בה", "כלל", "עול", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "עול", "אין", "מידי", "אחרינא", "לא", "אשר", "רבויא", "הוא"]

def words : List String := paragraph18 ++ paragraph19
abbrev disqualifies (yoke worked : Bool) := yoke || worked

theorem textualCase (y : Bool) :
    ((words.drop 28).take 9 = ["עול", "פוסל", "בין", "בשעת", "עבודה", "בין", "שלא", "בשעת", "עבודה"] ∧
     (words.drop 37).take 7 = ["שאר", "עבודות", "אין", "פוסלות", "אלא", "בשעת", "עבודה"]) ∧
    (disqualifies y true ≠ disqualifies y false ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y w : Bool) :
    ((words.drop 59).take 8 = ["עול", "אין", "מידי", "אחרינא", "לא", "אשר", "רבויא", "הוא"]) ∧
    (disqualifies y w ≠ y ↔ y = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases w <;> decide

end Talmud.APlacedYokeAndOtherLabor
