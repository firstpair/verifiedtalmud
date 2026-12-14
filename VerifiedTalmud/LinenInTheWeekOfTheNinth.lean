import VerifiedTalmud.Catalog
/-! 29b:6–7. It is barred whether the clothes are for now or are set aside for afterwards. Pressing rules do not apply to linen, yet wearing it is barred in the week of the fast. Rav Yitzḥak bar Giyorei, who sent the ruling, has no catalog entry. -/
namespace Talmud.LinenInTheWeekOfTheNinth
open Catalog

def paragraph6 : List String := ["מיתיבי", "אסור", "לכבס", "לפני", "תשעה", "באב", "אפילו", "להניח", "לאחר", "תשעה", "באב", "וגיהוץ", "שלנו", "ככיבוס", "שלהן", "וכלי", "פשתן", "אין", "בהם", "משום", "גיהוץ", "תיובתא"]
def paragraph7 : List String := ["שלח", "רב", "יצחק", "בר", "גיורי", "משמיה", "דרבי", "יוחנן", "אע\"פ", "שאמרו", "כלי", "פשתן", "אין", "בהן", "משום", "גיהוץ", "אבל", "אסור", "ללובשן", "בשבת", "שחל", "תשעה", "באב", "להיות", "בתוכה"]

def words : List String := paragraph6 ++ paragraph7
abbrev launderingBarred (toWearNow toSetAside : Bool) := toWearNow || toSetAside
abbrev wearingBarred (linen weekOfNinth : Bool) := linen && weekOfNinth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 10 = ["אסור", "לכבס", "לפני", "תשעה", "באב", "אפילו", "להניח", "לאחר", "תשעה", "באב"]) ∧
    (launderingBarred w s = false ↔ w = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (l k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 9 = ["אבל", "אסור", "ללובשן", "בשבת", "שחל", "תשעה", "באב", "להיות", "בתוכה"]) ∧
    (wearingBarred l k = true ↔ l = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases k <;> decide

end Talmud.LinenInTheWeekOfTheNinth
