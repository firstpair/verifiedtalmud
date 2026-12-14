import VerifiedTalmud.Catalog
/-! 31a:21–23. The verse cited about Balaam speaks of the eye in the singular. Assume two eyes before the event. A true flag means the woman emits seed first. The rule assigns a male child to that case and a female child to the other. -/
namespace Talmud.SeedOrderAndChild
open Catalog

def paragraph21 : List String := ["ועל", "דבר", "זה", "נסמית", "עינו", "של", "בלעם", "הרשע", "אמר", "מי", "שהוא", "טהור", "וקדוש", "ומשרתיו", "טהורים", "וקדושים", "יציץ", "בדבר", "זה", "מיד", "נסמית", "עינו", "דכתיב", "(במדבר", "כד,", "ג)", "נאם", "הגבר", "שתום", "העין"]
def paragraph22 : List String := ["והיינו", "דאמר", "רבי", "יוחנן", "מאי", "דכתיב", "(בראשית", "ל,", "טז)", "וישכב", "עמה", "בלילה", "הוא", "מלמד", "שהקב\"ה", "סייע", "באותו", "מעשה", "שנאמר", "(בראשית", "מט,", "יד)", "יששכר", "חמור", "גרם", "חמור", "גרם", "לו", "ליששכר"]
def paragraph23 : List String := ["אמר", "רבי", "יצחק", "אמר", "רבי", "אמי", "אשה", "מזרעת", "תחילה", "יולדת", "זכר", "איש", "מזריע", "תחילה", "יולדת", "נקבה", "שנאמר", "(ויקרא", "יג,", "כט)", "אשה", "כי", "תזריע", "וילדה", "זכר"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev male (womanFirst : Bool) := womanFirst

def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((words.drop 6).take 1 = ["בלעם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 1 = ["יוחנן"]) else
  if p = «issachar» then decide ((words.drop 58).take 1 = ["ליששכר"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 59).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «rabbi-ammi» then decide ((words.drop 64).take 1 = ["אמי"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «issachar» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 2 = ["נסמית", "עינו"]) ∧
    (e = 2 → e - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «balaam» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «issachar» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 65).take 10 = ["אשה", "מזרעת", "תחילה", "יולדת", "זכר", "איש", "מזריע", "תחילה", "יולדת", "נקבה"]) ∧
    (male a ≠ male b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeedOrderAndChild
