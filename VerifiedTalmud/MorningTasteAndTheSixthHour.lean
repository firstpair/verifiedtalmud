import VerifiedTalmud.Catalog
/-! 12b:15–16. Abaye: only for one who tasted nothing in the morning. The flags mark eating after the sixth hour and a morning taste. Rav Ashi: as Rabbi Meir and Rabbi Yehuda dispute about testimony, so about leaven, and the answers given are genuine. The hours follow the mishna: Rabbi Meir permits eating through the fifth hour, Rabbi Yehuda through the fourth; the flag marks Rabbi Yehuda’s view. The two Tannaim are not named in the cited words. -/
namespace Talmud.MorningTasteAndTheSixthHour
open Catalog

def paragraph15 : List String := ["מכאן", "ואילך", "כזורק", "אבן", "לחמת", "אמר", "אביי", "לא", "אמרן", "אלא", "דלא", "טעים", "מידי", "בצפרא", "אבל", "טעים", "מידי", "בצפרא", "לית", "לן", "בה"]
def paragraph16 : List String := ["אמר", "רב", "אשי", "כמחלוקת", "בעדות", "כך", "מחלוקת", "בחמץ", "פשיטא", "היינו", "הך", "דאמרינן", "הא", "קא", "משמע", "לן", "שינויי", "דשנינן", "שינויא", "הוא", "ולא", "תימא", "תנאי", "היא"]

def words : List String := paragraph15 ++ paragraph16
abbrev beneficial (afterSixth tastedMorning : Bool) := !afterSixth || tastedMorning
abbrev lastEatingHour (yehudaView : Bool) : Nat := if yehudaView then 4 else 5

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 4 = ["אמר", "רב", "אשי", "כמחלוקת"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 7 = ["אבל", "טעים", "מידי", "בצפרא", "לית", "לן", "בה"]) ∧
    (beneficial true t = t ∧ beneficial false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 5 = ["כמחלוקת", "בעדות", "כך", "מחלוקת", "בחמץ"]) ∧
    (lastEatingHour y + (if y then 1 else 0) = 5) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MorningTasteAndTheSixthHour
