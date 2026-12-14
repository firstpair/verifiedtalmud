import VerifiedTalmud.Catalog
/-! 32a:14–16. The first flag selects the lenient opinion and the second marks the clay pans that Rav Yehuda and Abaye go on to define. Hollowing a lamp stays forbidden in both opinions. Rabbi Ḥiyya’s case supplies same-day use. The answer attributed to Rava limits it to sweating and to the time before the decree. -/
namespace Talmud.ClayPansAndCharcoal
open Catalog

def paragraph14 : List String := ["תנו", "רבנן", "אין", "פוחתין", "את", "הנר", "ואין", "עושין", "אלפסין", "חרניות", "ביום", "טוב", "רבן", "שמעון", "בן", "גמליאל", "מתיר", "באלפסין", "חרניות", "מאי", "חרניות", "אמר", "רב", "יהודה", "ערניות", "מאי", "ערניות", "אמר", "אביי", "צעי", "חקלייתא"]
def paragraph15 : List String := ["ואין", "עושין", "פחמין", "פשיטא", "למאי", "חזי", "תני", "רבי", "חייא", "לא", "נצרכה", "אלא", "למוסרן", "לאוליירין", "לבו", "ביום"]
def paragraph16 : List String := ["ובו", "ביום", "מי", "שרי", "כדאמר", "רבא", "להזיע", "וקודם", "גזרה", "הכא", "נמי", "להזיע", "וקודם", "גזרה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev permitted (lenient pan : Bool) := lenient && pan
abbrev usable (sameDay sweat beforeDecree : Bool) := sameDay && sweat && beforeDecree

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  if p = «abaye» then decide ((words.drop 28).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 39).take 1 = ["חייא"]) else
  if p = «rava» then decide ((words.drop 52).take 1 = ["רבא"]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 10 = ["אין", "פוחתין", "את", "הנר", "ואין", "עושין", "אלפסין", "חרניות", "ביום", "טוב"] ∧
     (words.drop 16).take 3 = ["מתיר", "באלפסין", "חרניות"]) ∧
    (permitted l p = true ↔ l = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 4 = ["למוסרן", "לאוליירין", "לבו", "ביום"] ∧
     (words.drop 53).take 3 = ["להזיע", "וקודם", "גזרה"]) ∧
    (usable true s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.ClayPansAndCharcoal
