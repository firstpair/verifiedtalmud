import VerifiedTalmud.Catalog
/-! 53b:22–23. Ulla says levuvin is a hide tied over the hearts of rams so that wolves will not attack them. The flag marks protection against wolves. Rav Naḥman bar Yitzḥak says it is a hide tied under the male organ so that the rams will not mount the females, not a protection against wolves. -/
namespace Talmud.UllaAndNahmanBarYitzhakOnLevuvin
open Catalog

def paragraph22 : List String := ["עולא", "אמר", "עור", "שקושרין", "להם", "כנגד", "לבם", "כדי", "שלא", "יפלו", "עליהן", "זאבים", "זאבים", "אזכרים", "נפלי", "אנקיבות", "לא", "נפלי", "משום", "דמסגו", "בריש", "עדרא", "וזאבין", "בריש", "עדרא", "נפלי", "בסוף", "עדרא", "לא", "נפלי", "אלא", "משום", "דשמני", "ובנקבות", "ליכא", "שמני", "ותו", "מי", "ידעי", "בין", "הני", "להני", "אלא", "משום", "דזקפי", "חוטמייהו", "ומסגו", "כי", "דוו"]
def paragraph23 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "עור", "שקושרין", "להן", "תחת", "זכרותן", "כדי", "שלא", "יעלו", "על", "הנקבות", "ממאי", "מדקתני", "סיפא", "והרחלים", "יוצאות", "שחוזות", "מאי", "שחוזות", "שאוחזין", "האליה", "שלהן", "למעלה", "כדי", "שיעלו", "עליהן", "זכרים", "רישא", "כדי", "שלא", "יעלו", "על", "הנקבות", "וסיפא", "כדי", "שיעלו", "עליהן", "זכרים"]

def words : List String := paragraph22 ++ paragraph23
abbrev overHeart (p : Person) (againstWolves : Bool) : Bool := if p = «ulla» then againstWolves else !againstWolves

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["עולא", "אמר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 49).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 12 = ["עולא", "אמר", "עור", "שקושרין", "להם", "כנגד", "לבם", "כדי", "שלא", "יפלו", "עליהן", "זאבים"]) ∧
    (overHeart «ulla» w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 49).take 15 = ["רב", "נחמן", "בר", "יצחק", "אמר", "עור", "שקושרין", "להן", "תחת", "זכרותן", "כדי", "שלא", "יעלו", "על", "הנקבות"]) ∧
    (overHeart «rav-nahman-b-yitzhak» w = !w ∧ overHeart «ulla» true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UllaAndNahmanBarYitzhakOnLevuvin
