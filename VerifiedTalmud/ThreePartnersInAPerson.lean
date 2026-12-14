import VerifiedTalmud.Catalog
/-! 31a:9–10. The Holy One, the father and the mother, one each. The first flag marks that the Holy One has taken His part, the second the parents’ part. Rav Pappa compares it to meat without salt. -/
namespace Talmud.ThreePartnersInAPerson
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "שלשה", "שותפין", "יש", "באדם", "הקב\"ה", "ואביו", "ואמו", "אביו", "מזריע", "הלובן", "שממנו", "עצמות", "וגידים", "וצפרנים", "ומוח", "שבראשו", "ולובן", "שבעין", "אמו", "מזרעת", "אודם", "שממנו", "עור", "ובשר", "ושערות", "ושחור", "שבעין", "והקב\"ה", "נותן", "בו", "רוח", "ונשמה", "וקלסתר", "פנים", "וראיית", "העין", "ושמיעת", "האוזן", "ודבור", "פה", "והלוך", "רגלים", "ובינה", "והשכל"]
def paragraph10 : List String := ["וכיון", "שהגיע", "זמנו", "להפטר", "מן", "העולם", "הקב\"ה", "נוטל", "חלקו", "וחלק", "אביו", "ואמו", "מניח", "לפניהם", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "פוץ", "מלחא", "ושדי", "בשרא", "לכלבא"]

def words : List String := paragraph9 ++ paragraph10
abbrev leftBehind (godsPartTaken parentsPart : Bool) := godsPartTaken && parentsPart

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 60).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (g f m : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 7 = ["שלשה", "שותפין", "יש", "באדם", "הקב\"ה", "ואביו", "ואמו"]) ∧
    (g = 1 → f = 1 → m = 1 → g + f + m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 52).take 8 = ["הקב\"ה", "נוטל", "חלקו", "וחלק", "אביו", "ואמו", "מניח", "לפניהם"]) ∧
    (leftBehind g p = true ↔ (g = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

end Talmud.ThreePartnersInAPerson
