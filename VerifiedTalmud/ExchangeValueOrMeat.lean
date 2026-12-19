import VerifiedTalmud.Catalog
/-! 28b:1, 28b:2, 28b:4. For two objects assessed against each other the acquisition of one party’s object establishes responsibility for the counterpart. Treat meat as produce for exchange. Rav Sheshet’s allowance and Rav Naḥman’s restriction diverge there, although both allow the ordinary implement case. On the answer for Rav Naḥman grounded in Rabbi Yoḥanan’s monetary rule, apply an existing debt for an ox toward the purchase of the cow. This does not require meat as a token. -/
namespace Talmud.ExchangeValueOrMeat
open Catalog

def paragraph1 : List String := ["כיון", "שזכה", "זה", "נתחייב", "בחליפין", "דיקא", "נמי", "דקתני", "כיצד", "החליף", "שור", "בפרה", "או", "חמור", "בשור", "ש\"מ"]
def paragraph2 : List String := ["ולמאי", "דסליק", "אדעתין", "מעיקרא", "דמטבע", "נעשה", "חליפין", "מאי", "כיצד", "ה\"ק", "פירות", "נמי", "עבדי", "חליפין", "כיצד", "החליף", "בשר", "שור", "בפרה", "או", "בשר", "חמור", "בשור", "כיון", "שזכה", "זה", "נתחייב", "בחליפין"]
def paragraph4 : List String := ["ה\"ק", "יש", "דמים", "שהן", "כחליפין", "כיצד", "החליף", "דמי", "שור", "בפרה", "או", "דמי", "חמור", "בשור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph4
def context28ap10 : List String := ["גמ׳", "חליפין", "מאי", "ניהו", "מטבע", "שמע", "מינה", "מטבע", "נעשה", "חליפין", "אמר", "רב", "יהודה", "הכי", "קאמר", "כל", "הנישום", "דמים", "באחר"]
def context28bp3 : List String := ["הניחא", "לרב", "ששת", "דאמר", "פירות", "עבדי", "חליפין", "אלא", "לר\"נ", "דאמר", "פירות", "לא", "עבדי", "חליפין", "מאי", "איכא", "למימר"]
def context28bp5 : List String := ["מ\"ט", "סבר", "לה", "כר'", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "ומה", "טעם", "אמרו", "משיכה", "קונה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חיטיך", "בעלייה"]
def exchange (priced taken : Bool) := priced && taken
def produceRoute (admitsProduce meat : Bool) := !meat || admitsProduce
def creditRoute (priceDue offset : Bool) := priceDue && offset
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context28ap10.drop 10).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-sheshet» then decide ((context28bp3.drop 1).take 2 = ["לרב", "ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context28bp3.drop 8).take 1 = ["לר\"נ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context28bp5.drop 3).take 2 = ["כר'", "יוחנן"]) else
  false

theorem valuedItems (took : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 4 = ["כיצד", "החליף", "שור", "בפרה"]) ∧
    (exchange true took = took) := by
  refine ⟨by decide, ?_⟩
  cases took <;> decide

theorem meat  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 30).take 5 = ["כיצד", "החליף", "בשר", "שור", "בפרה"]) ∧
    (produceRoute true true ≠ produceRoute false true ∧ produceRoute false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem price  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 4 = ["יש", "דמים", "שהן", "כחליפין"]) ∧
    (creditRoute true true = true ∧ produceRoute false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeValueOrMeat
