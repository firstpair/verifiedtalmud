import VerifiedTalmud.Catalog
/-! 12b:3–4. Count the two groups in the saying. Let n count those present. The story has them gather until there are ten. -/
namespace Talmud.ProphecyAndQuorumOfTen
open Catalog

def paragraph3 : List String := ["א\"ר", "יוחנן", "מיום", "שחרב", "בית", "המקדש", "ניטלה", "נבואה", "מן", "הנביאים", "וניתנה", "לשוטים", "ולתינוקות", "לשוטים", "מאי", "היא", "כי", "הא", "דמר", "בר", "רב", "אשי", "דהוה", "קאי", "ברסתקא", "דמחוזא", "שמעיה", "לההוא", "שוטה", "דקאמר", "ריש", "מתיבתא", "דמליך", "במתא", "מחסיא", "טביומי", "חתים", "אמר", "מאן", "חתים", "טביומי", "ברבנן", "אנא", "שמע", "מינה", "לדידי", "קיימא", "לי", "שעתא", "קם", "אתא", "אדאתא", "אימנו", "רבנן", "לאותביה", "לרב", "אחא", "מדפתי", "ברישא"]
def paragraph4 : List String := ["כיון", "דשמעי", "דאתא", "שדור", "זוגא", "דרבנן", "לגביה", "לאימלוכי", "ביה", "עכביה", "הדר", "שדור", "זוגא", "דרבנן", "אחרינא", "עכביה", "גביה", "עד", "דמלו", "בי", "עשרה", "כיון", "דמלו", "בי", "עשרה", "פתח", "הוא", "ותנא", "ודרש", "לפי", "שאין", "פותחין", "בכלה", "פחות", "מעשרה"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 18).take 4 = ["דמר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (f c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 6).take 7 = ["ניטלה", "נבואה", "מן", "הנביאים", "וניתנה", "לשוטים", "ולתינוקות"]) ∧
    (f = 1 → c = 1 → f + c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 88).take 6 = ["לפי", "שאין", "פותחין", "בכלה", "פחות", "מעשרה"]) ∧
    (n < 10 ↔ ¬ 10 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProphecyAndQuorumOfTen
