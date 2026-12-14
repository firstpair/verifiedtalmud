import VerifiedTalmud.Catalog
/-! 42a:21–23. The proposed rule requires a blessing on making exactly those objects that a gentile cannot validly make. A sukka made by a gentile is valid. Tefillin made by a gentile are invalid, yet no blessing is said on making them, so they refute the rule. The teacher cited, Rav Ḥinnana son of Rava, has no catalog entry. -/
namespace Talmud.GentileMadeAndBlessing
open Catalog

def paragraph21 : List String := ["הרי", "סוכה", "דכשירה", "בעובד", "כוכבים", "דתניא", "סוכת", "עובדי", "כוכבים", "סוכת", "נשים", "סוכת", "בהמה", "סוכת", "כותיים", "סוכה", "מכל", "מקום", "כשירה", "ובלבד", "שתהא", "מסוככת", "כהילכתה"]
def paragraph22 : List String := ["ובישראל", "אין", "צריך", "לברך", "דתניא", "העושה", "סוכה", "לעצמו", "אומר", "ברוך", "אתה", "ה'", "אלהינו", "מלך", "העולם", "שהחיינו", "וקימנו", "והגיענו", "לזמן", "הזה", "בא", "לישב", "בה", "אומר", "ברוך", "אתה", "ה'", "אלהינו", "מלך", "העולם", "אשר", "קדשנו", "במצותיו", "וצונו", "לישב", "בסוכה", "ואילו", "לעשות", "סוכה", "לא", "מברך"]
def paragraph23 : List String := ["תפילין", "תיובתיה", "והרי", "תפילין", "דפסולות", "בעובד", "כוכבים", "דתני", "רב", "חיננא", "בריה", "דרבא"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev fits (validByGentile blessing : Bool) := validByGentile != blessing

theorem textualCase (b : Bool) :
    ((words.drop 15).take 4 = ["סוכה", "מכל", "מקום", "כשירה"]) ∧
    (fits true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 64).take 5 = ["תפילין", "תיובתיה", "והרי", "תפילין", "דפסולות"]) ∧
    (fits false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GentileMadeAndBlessing
