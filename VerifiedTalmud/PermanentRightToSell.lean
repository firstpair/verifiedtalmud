import VerifiedTalmud.Catalog
/-! 28a:7–8. The flags record a right to sell and that the right is permanent, as with an animal. The right to sell her is not permanent. -/
namespace Talmud.PermanentRightToSell
open Catalog

def paragraph7 : List String := ["בהמה", "למה", "לי", "לכדתניא", "יכול", "יחרים", "אדם", "בנו", "ובתו", "עבדו", "ושפחתו", "העבריים", "ושדה", "מקנתו", "תלמוד", "לומר", "בהמה", "מה", "בהמה", "יש", "לו", "רשות", "למוכרה", "אף", "כל", "שיש", "לו", "רשות", "למוכרה"]
def paragraph8 : List String := ["והלא", "בתו", "קטנה", "יש", "לו", "רשות", "למוכרה", "יכול", "יחרימנה", "תלמוד", "לומר", "בהמה", "מה", "בהמה", "יש", "לו", "רשות", "למוכרה", "לעולם", "אף", "כל", "שיש", "לו", "רשות", "למוכרה", "לעולם:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayDevote (sell forever : Bool) := sell && forever

theorem textualCase (s f : Bool) :
    ((words.drop 48).take 7 = ["אף", "כל", "שיש", "לו", "רשות", "למוכרה", "לעולם:"]) ∧
    (mayDevote s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence  :
    ((words.drop 29).take 7 = ["והלא", "בתו", "קטנה", "יש", "לו", "רשות", "למוכרה"]) ∧
    (mayDevote true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermanentRightToSell
