import VerifiedTalmud.Catalog
/-! 22b:11. In Rava’s cases, an instruction identifying the particular property is exactly what allows intervention without appointing a guardian. Naming the property changes the need for a guardian exactly when an order to give has been made. It leaves the decision to intervene intact. -/
namespace Talmud.RavaOnEstateInstructions
open Catalog

def words : List String := ["אמר", "רבא", "הלכתא", "אין", "נזקקין", "לנכסי", "יתומין", "ואם", "אמר", "תנו", "נזקקין", "שדה", "זו", "ומנה", "זו", "נזקקין", "ואין", "מעמידין", "אפוטרופוס", "שדה", "סתם", "ומנה", "סתם", "נזקקין", "ומעמידין", "אפוטרופוס"]

def intervene (order : Bool) := order
def guardian (order specified : Bool) := order && !specified

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["אין", "נזקקין", "לנכסי", "יתומין", "ואם", "אמר", "תנו", "נזקקין"] ∧
     (words.drop 11).take 8 = ["שדה", "זו", "ומנה", "זו", "נזקקין", "ואין", "מעמידין", "אפוטרופוס"]) ∧
    ((intervene o = true ∧ guardian o s = false) ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 15 = ["שדה", "זו", "ומנה", "זו", "נזקקין", "ואין", "מעמידין", "אפוטרופוס", "שדה", "סתם", "ומנה", "סתם", "נזקקין", "ומעמידין", "אפוטרופוס"]) ∧
    ((guardian o true ≠ guardian o false ↔ intervene o = true) ∧ guardian false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaOnEstateInstructions
