import VerifiedTalmud.Catalog
/-! 9b:9–10. Fix the rider’s request to give him the find. Vary whether delivery preceded the assertion. Compare actual recipients and assume the named poor person could also be the first encountered. -/
namespace Talmud.BeforeDeliveryAndTheFirstPoorRecipient
open Catalog

def paragraph9 : List String := ["מתני׳", "היה", "רוכב", "על", "גבי", "בהמה", "וראה", "את", "המציאה", "ואמר", "לחבירו", "תנה", "לי", "נטלה", "ואמר", "אני", "זכיתי", "בה", "זכה", "בה", "אם", "משנתנה", "לו", "אמר", "אני", "זכיתי", "בה", "תחלה", "לא", "אמר", "כלום:"]
def paragraph10 : List String := ["גמ׳", "תנן", "התם", "מי", "שליקט", "את", "הפאה", "ואמר", "הרי", "זו", "לפלוני", "עני", "ר'", "אליעזר", "אומר", "זכה", "לו", "וחכמים", "אומרים", "יתננה", "לעני", "הנמצא", "ראשון"]

def words : List String := paragraph9 ++ paragraph10
abbrev finderWins (delivered : Bool) := !delivered
abbrev namedGets (eliezer namedFirst : Bool) := eliezer || namedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 44).take 1 = ["אליעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 7 = ["נטלה", "ואמר", "אני", "זכיתי", "בה", "זכה", "בה"] ∧
     (words.drop 20).take 11 = ["אם", "משנתנה", "לו", "אמר", "אני", "זכיתי", "בה", "תחלה", "לא", "אמר", "כלום:"]) ∧
    (finderWins d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 43).take 11 = ["ר'", "אליעזר", "אומר", "זכה", "לו", "וחכמים", "אומרים", "יתננה", "לעני", "הנמצא", "ראשון"]) ∧
    (namedGets true f ≠ namedGets false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BeforeDeliveryAndTheFirstPoorRecipient
