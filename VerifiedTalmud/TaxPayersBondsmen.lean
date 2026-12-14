import VerifiedTalmud.Catalog
/-! 46a:12–13. Whether those whose head tax Pappa bar Abba’s household paid and then put to work need a bill of manumission; the first flag marks a man who paid his own tax, the second that another paid it. Their deeds lie in the king’s archive, and the king decreed that one who does not pay the tax is enslaved to the one who pays it; so they are slaves and need a bill. One who paid his own tax is not enslaved. -/
namespace Talmud.TaxPayersBondsmen
open Catalog

def paragraph12 : List String := ["א\"ל", "רב", "פפא", "לרבא", "חזי", "מר", "הני", "דבי", "פפא", "בר", "אבא", "דיהבי", "זוזי", "לאינשי", "לכרגייהו", "ומשעבדי", "בהו", "כי", "נפקי", "צריכי", "גיטא", "דחירותא", "או", "לא"]
def paragraph13 : List String := ["א\"ל", "איכו", "שכיבי", "לא", "אמרי", "לכו", "הא", "מילתא", "הכי", "א\"ר", "ששת", "מוהרקייהו", "דהני", "בטפסא", "דמלכא", "מנח", "ומלכא", "אמר", "מאן", "דלא", "יהיב", "כרגא", "משתעבד", "למאן", "דיהיב", "כרגא"]

def words : List String := paragraph12 ++ paragraph13
abbrev enslaved (paidOwnTax payerPaid : Bool) : Bool := !paidOwnTax && payerPaid

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «pappa-b-abba» then decide ((words.drop 8).take 3 = ["פפא", "בר", "אבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 34).take 2 = ["ששת", "מוהרקייהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «pappa-b-abba» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 5 = ["צריכי", "גיטא", "דחירותא", "או", "לא"]) ∧
    (enslaved false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «pappa-b-abba» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 40).take 10 = ["ומלכא", "אמר", "מאן", "דלא", "יהיב", "כרגא", "משתעבד", "למאן", "דיהיב", "כרגא"]) ∧
    (enslaved true p = false ∧ enslaved false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TaxPayersBondsmen
