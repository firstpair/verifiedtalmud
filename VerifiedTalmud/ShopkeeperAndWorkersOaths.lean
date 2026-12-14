import VerifiedTalmud.Catalog
/-! 45a:3–4. He told the shopkeeper to give his workers a sela. The shopkeeper says he gave it and the workers say they did not receive it, so he pays the sela twice. One of the two sides is certainly wrong, so if both swear one oath is false. He therefore has both collect without an oath. -/
namespace Talmud.ShopkeeperAndWorkersOaths
open Catalog

def paragraph3 : List String := ["והחנוני", "על", "פנקסו", "כיצד", "לא", "שיאמר", "לו", "כתוב", "על", "פנקסי", "שאתה", "חייב", "לי", "מאתים", "זוז", "אלא", "אומר", "לו", "תן", "לבני", "סאתים", "חטין", "תן", "לפועלי", "סלע", "מעות", "הוא", "אומר", "נתתי", "והן", "אומרים", "לא", "נטלנו", "הוא", "נשבע", "ונוטל", "והן", "נשבעין", "ונוטלין"]
def paragraph4 : List String := ["אמר", "בן", "ננס", "כיצד", "אלו", "ואלו", "באין", "לידי", "שבועת", "שוא", "אלא", "הוא", "נוטל", "שלא", "בשבועה", "והן", "נוטלין", "שלא", "בשבועה"]

def words : List String := paragraph3 ++ paragraph4
abbrev paidOut (payees sela : Nat) : Nat := payees * sela
abbrev vainOath (shopkeeperSwears workersSwear : Bool) := shopkeeperSwears && workersSwear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 40).take 2 = ["בן", "ננס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 33).take 6 = ["הוא", "נשבע", "ונוטל", "והן", "נשבעין", "ונוטלין"]) ∧
    (paidOut 2 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 45).take 4 = ["באין", "לידי", "שבועת", "שוא"]) ∧
    (vainOath true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ShopkeeperAndWorkersOaths
