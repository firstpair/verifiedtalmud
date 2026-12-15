import VerifiedTalmud.Catalog
/-! 14b:9–10. The first flag marks land, the second slaves or documents. Price fraud does not apply to land, nor to slaves and documents, so the criterion holds for both and cannot single out land. The Hebrew spells רבה בר עולא; the catalog entry rava-bar-ulla covers this spelling. The flags are as before. Slaves and documents are also acquired with money, so this criterion fails in the same way. -/
namespace Talmud.LandSinglesOutNeitherFraudNorMoney
open Catalog

def paragraph9 : List String := ["אמר", "רבה", "בר", "עולא", "דבר", "השוה", "כל", "כסף", "מאי", "ניהו", "דבר", "שאין", "לו", "אונאה", "עבדים", "ושטרות", "נמי", "אין", "להן", "אונאה"]
def paragraph10 : List String := ["אלא", "אמר", "רבה", "בר", "עולא", "דבר", "הנקנה", "בכסף", "עבדים", "ושטרות", "נמי", "נקנין", "בכסף"]

def words : List String := paragraph9 ++ paragraph10
abbrev noFraud (land slaveOrDocument : Bool) : Bool := land || slaveOrDocument
abbrev boughtWithMoney (land slaveOrDocument : Bool) : Bool := land || slaveOrDocument

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "בר", "עולא"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 10).take 4 = ["דבר", "שאין", "לו", "אונאה"]) ∧
    (noFraud l true = true ∧ noFraud true s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava-bar-ulla» = true ∧
     (words.drop 25).take 3 = ["דבר", "הנקנה", "בכסף"]) ∧
    (boughtWithMoney false true = true ∧ boughtWithMoney l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LandSinglesOutNeitherFraudNorMoney
