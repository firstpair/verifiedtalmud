import VerifiedTalmud.Catalog
/-! 84a:22–24. Count coins in the purse. The saying follows Rav’s remark about heeding the elder’s advice on diet. The flags record selling a field and buying goats. The reverse exchange is the one advised against. -/
namespace Talmud.CoinToTheShopkeeper
open Catalog

def paragraph22 : List String := ["אמר", "רב", "צריכין", "אנו", "לחוש", "לדברי", "זקן", "א\"ר", "יוחנן", "אבא", "ממשפחת", "בריאים", "הוה", "אבל", "כגון", "אנו", "מי", "שיש", "לו", "פרוטה", "בתוך", "כיסו", "יריצנה", "לחנווני", "א\"ר", "נחמן", "כגון", "אנו", "לווין", "ואוכלין"]
def paragraph23 : List String := ["(משלי", "כז,", "כו)", "כבשים", "ללבושך", "מגז", "כבשים", "יהא", "מלבושך", "(משלי", "כז,", "כו)", "ומחיר", "שדה", "עתודים", "לעולם", "ימכור", "אדם", "שדה", "ויקח", "עתודים", "ואל", "ימכור", "אדם", "עתודים", "ויקח", "שדה", "(משלי", "כז,", "כז)", "ודי", "חלב", "עזים", "דיו", "לאדם", "שיתפרנס", "מחלב", "גדיים", "וטלאים", "שבתוך", "ביתו"]
def paragraph24 : List String := ["(משלי", "כז,", "כז)", "ללחמך", "ללחם", "ביתך", "לחמך", "קודם", "ללחם", "ביתך", "(משלי", "כז,", "כז)", "וחיים", "לנערותיך", "אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "תן", "חיים", "לנערותיך", "מיכן", "למדה", "תורה", "דרך", "ארץ", "שלא", "ילמד", "אדם", "את", "בנו", "בשר", "ויין"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev advised (sellField buyGoats : Bool) := sellField && buyGoats

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "צריכין"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 8 = ["מי", "שיש", "לו", "פרוטה", "בתוך", "כיסו", "יריצנה", "לחנווני"]) ∧
    (1 ≤ c → c - 1 < c ∧ (c - 1) + 1 = c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 45).take 12 = ["לעולם", "ימכור", "אדם", "שדה", "ויקח", "עתודים", "ואל", "ימכור", "אדם", "עתודים", "ויקח", "שדה"]) ∧
    (advised s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.CoinToTheShopkeeper
