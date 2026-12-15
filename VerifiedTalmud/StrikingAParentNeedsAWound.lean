import VerifiedTalmud.Catalog
/-! 84b:6–7. The flags mark that the victim is an adult man and that he is viable. From “a man” alone one would think only an adult, subject to commandments, is meant; “any soul” extends it, but alone would include nonviable infants, so both verses are needed. The flags mark that he struck a parent and that he made a wound. The mishna makes him liable only with both. -/
namespace Talmud.StrikingAParentNeedsAWound
open Catalog

def paragraph6 : List String := ["ואצטריך", "למיכתב", "מכה", "איש", "ואיצטריך", "למכתב", "כל", "מכה", "נפש", "דאי", "כתב", "רחמנא", "מכה", "איש", "ומת", "הוה", "אמינא", "איש", "דבר", "מצוה", "אין", "קטן", "לא", "כתב", "רחמנא", "כל", "מכה", "נפש", "ואי", "כתב", "רחמנא", "כל", "מכה", "נפש", "הוה", "אמינא", "אפילו", "נפלים", "אפילו", "בן", "שמונה", "צריכי"]
def paragraph7 : List String := ["ואימא", "אע\"ג", "דלא", "עביד", "ביה", "חבורה", "אלמה", "תנן", "המכה", "אביו", "ואמו", "אינו", "חייב", "עד", "שיעשה", "בהן", "חבורה"]

def words : List String := paragraph6 ++ paragraph7
abbrev coveredByMan (adult viable : Bool) : Bool := adult && viable
abbrev liableForStriking (strikesParent wounds : Bool) : Bool := strikesParent && wounds

theorem textualCase (a v : Bool) :
    ((words.drop 17).take 6 = ["איש", "דבר", "מצוה", "אין", "קטן", "לא"]) ∧
    (coveredByMan a v = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 53).take 6 = ["אינו", "חייב", "עד", "שיעשה", "בהן", "חבורה"]) ∧
    (liableForStriking s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.StrikingAParentNeedsAWound
