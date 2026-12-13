import VerifiedTalmud.Catalog
/-! 88b:7. When Moses ascends, the angels describe the Torah as concealed for nine hundred, seventy and four generations before creation. The three components sum to 974. The stated span falls twenty-six generations short of a thousand. This comparison adds no chronology to the account. -/
namespace Talmud.HiddenTreasureBeforeCreation
open Catalog

def words : List String := ["ואריב\"ל", "בשעה", "שעלה", "משה", "למרום", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "מה", "לילוד", "אשה", "בינינו", "אמר", "להן", "לקבל", "תורה", "בא", "אמרו", "לפניו", "חמודה", "גנוזה", "שגנוזה", "לך", "תשע", "מאות", "ושבעים", "וארבעה", "דורות", "קודם", "שנברא", "העולם", "אתה", "מבקש", "ליתנה", "לבשר", "ודם", "(תהלים", "ח,", "ה)", "מה", "אנוש", "כי", "תזכרנו", "ובן", "אדם", "כי", "תפקדנו", "ה'", "אדונינו", "מה", "אדיר", "שמך", "בכל", "הארץ", "אשר", "תנה", "הודך", "על", "השמים"]

def beforeCreation (hundreds tens ones : Nat) := hundreds = 9 ∧ tens = 7 ∧ ones = 4

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 1 = ["משה"]) else
  false

theorem textualCase (h t u : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 1).take 4 = ["בשעה", "שעלה", "משה", "למרום"] ∧
     (words.drop 26).take 8 = ["תשע", "מאות", "ושבעים", "וארבעה", "דורות", "קודם", "שנברא", "העולם"]) ∧
    (beforeCreation h t u → h*100+t*10+u = 974) := by
  refine ⟨by decide, ?_⟩
  unfold beforeCreation
  omega

theorem consequence (h t u n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 26).take 5 = ["תשע", "מאות", "ושבעים", "וארבעה", "דורות"]) ∧
    (beforeCreation h t u → h*100+t*10+u + n = 1000 → n = 26) := by
  refine ⟨by decide, ?_⟩
  unfold beforeCreation
  omega

end Talmud.HiddenTreasureBeforeCreation
