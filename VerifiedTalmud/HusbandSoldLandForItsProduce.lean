import VerifiedTalmud.Catalog
/-! 80b:4–5. The first flag marks Abaye’s reason, that she may be embarrassed, the second Rava’s, household comfort. Ordinarily both apply and the sale is void. The list holds the cases the Gemara names where only one reason applies: land near the town, a husband who is a sharecropper, and money he uses in business. There are three. -/
namespace Talmud.HusbandSoldLandForItsProduce
open Catalog

def paragraph4 : List String := ["והלכתא", "בעל", "שמכר", "קרקע", "לפירות", "לא", "עשה", "ולא", "כלום", "מ\"ט", "אביי", "אמר", "חיישינן", "שמא", "תכסיף", "רבא", "אמר", "משום", "רווח", "ביתא"]
def paragraph5 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "ארעא", "דמקרב", "למתא", "אי", "נמי", "בעל", "אריס", "הוא", "אי", "נמי", "זוזי", "וקא", "עביד", "בהו", "עיסקא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev saleVoid (embarrassment householdComfort : Bool) := embarrassment || householdComfort
abbrev differences : List String := ["land near the town", "husband is a sharecropper", "money used in business"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 3 = ["אביי", "אמר", "חיישינן"]) else
  if p = «rava» then decide ((words.drop 15).take 3 = ["רבא", "אמר", "משום"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["והלכתא", "בעל", "שמכר", "קרקע", "לפירות", "לא", "עשה", "ולא", "כלום"]) ∧
    (saleVoid true true = true ∧ saleVoid a true = true ∧ saleVoid true r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 17 = ["איכא", "בינייהו", "ארעא", "דמקרב", "למתא", "אי", "נמי", "בעל", "אריס", "הוא", "אי", "נמי", "זוזי", "וקא", "עביד", "בהו", "עיסקא:"]) ∧
    (differences.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandSoldLandForItsProduce
