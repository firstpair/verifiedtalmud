import VerifiedTalmud.Catalog
/-! 11b:5–7. The flags say the benefit of discretion counts as money and that movables are acquired along with land. Rava: the benefit of discretion is not money, so it cannot be acquired by exchange nor along with land. The flags say another mind transfers the tithes and that they are ownerless. Rav Pappa: when another person transfers them, a courtyard can acquire them. The list gives the two answers in order. -/
namespace Talmud.ExchangeCannotAcquireDiscretion
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "שפיר", "עביד", "דלא", "קבלה", "וכי", "לא", "היה", "להם", "סודר", "לקנות", "ממנו", "בחליפין", "אלא", "טובת", "הנאה", "אינה", "ממון", "לקנות", "ממנו", "בחליפין", "הכא", "נמי", "טובת", "הנאה", "אינה", "ממון", "לקנות", "על", "גבי", "קרקע"]
def paragraph6 : List String := ["ולא", "היא", "מתנות", "כהונה", "נתינה", "כתיבא", "בהו", "חליפין", "דרך", "מקח", "וממכר", "הוא", "מטלטלין", "אגב", "מקרקע", "נתינה", "אלימתא", "היא"]
def paragraph7 : List String := ["רב", "פפא", "אמר", "דעת", "אחרת", "מקנה", "אותן", "שאני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev viaLand (benefitIsMoney movablesWithLand : Bool) : Bool := benefitIsMoney && movablesWithLand
abbrev courtyardWorks (anotherMindTransfers ownerless : Bool) : Bool := anotherMindTransfers
abbrev answers : List Person := [«rava», «rav-pappa»]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 50).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 8 = ["טובת", "הנאה", "אינה", "ממון", "לקנות", "על", "גבי", "קרקע"]) ∧
    (viaLand false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 53).take 5 = ["דעת", "אחרת", "מקנה", "אותן", "שאני"]) ∧
    (courtyardWorks true false = true ∧ answers = [«rava», «rav-pappa»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeCannotAcquireDiscretion
