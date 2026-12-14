import VerifiedTalmud.Catalog
/-! 15b:17–18. One who could have placed an eruv tavshilin and did not. Borrow on My account, sanctify the day, trust in Me and I will repay. -/
namespace Talmud.TrustInMeAndIWillRepay
open Catalog

def paragraph17 : List String := ["מאי", "לאין", "נכון", "לו", "אמר", "רב", "חסדא", "למי", "שלא", "הניח", "עירובי", "תבשילין", "איכא", "דאמרי", "מי", "שלא", "היה", "לו", "להניח", "עירובי", "תבשילין", "אבל", "מי", "שהיה", "לו", "להניח", "עירובי", "תבשילין", "ולא", "הניח", "פושע", "הוא"]
def paragraph18 : List String := ["מאי", "כי", "חדות", "ה'", "היא", "מעוזכם", "אמר", "רבי", "יוחנן", "משום", "רבי", "אליעזר", "בר'", "שמעון", "אמר", "להם", "הקדוש", "ברוך", "הוא", "לישראל", "בני", "לוו", "עלי", "וקדשו", "קדושת", "היום", "והאמינו", "בי", "ואני", "פורע"]

def words : List String := paragraph17 ++ paragraph18
abbrev negligent (couldPlace placed : Bool) := couldPlace && !placed
abbrev repaid (borrowedForFestival trusted : Bool) := borrowedForFestival && trusted

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 42).take 4 = ["רבי", "אליעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 22).take 10 = ["מי", "שהיה", "לו", "להניח", "עירובי", "תבשילין", "ולא", "הניח", "פושע", "הוא"]) ∧
    (negligent true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 53).take 9 = ["לוו", "עלי", "וקדשו", "קדושת", "היום", "והאמינו", "בי", "ואני", "פורע"]) ∧
    (repaid true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TrustInMeAndIWillRepay
