import VerifiedTalmud.Catalog
/-! 39b:9–10. The flags mark that the slave pays his own value, that he receives a bill, and that the master’s monetary hold has lapsed. Rabbi says he may also go free by paying his value, as though sold to himself. Either money or a bill frees a slave, but this master has despaired, so his monetary hold has lapsed and only the bill remains. -/
namespace Talmud.FreedByMoneyOrByBill
open Catalog

def paragraph9 : List String := ["אמר", "מר", "אמר", "להם", "אומר", "אני", "אין", "לו", "תקנה", "אלא", "בשטר", "והתניא", "רבי", "אומר", "אומר", "אני", "אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא", "מפני", "שהוא", "כמוכרו", "לו"]
def paragraph10 : List String := ["הכי", "קאמר", "או", "בכסף", "או", "בשטר", "והאי", "פקע", "ליה", "כספיה", "ולאפוקי", "מהאי", "תנא"]

def words : List String := paragraph9 ++ paragraph10
abbrev freed (paysHimself bill moneyHoldLost : Bool) : Bool := (paysHimself && !moneyHoldLost) || bill

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 3 = ["והתניא", "רבי", "אומר"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 16).take 6 = ["אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא"]) ∧
    (freed true false false = true ∧ freed p true l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 4 = ["והאי", "פקע", "ליה", "כספיה"]) ∧
    (freed p false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FreedByMoneyOrByBill
