import VerifiedTalmud.Catalog
/-! 60b:17. His argument permits an explanation for delayed emergence in the first case. The model records the premises of this inference alone. There is no corresponding obstruction in handling food. Even prompt discovery leaves the earlier status in doubt under this view. -/
namespace Talmud.OshayaDelayedEvidence
open Catalog

def words : List String := ["בשלמא", "התם", "אימר", "שמש", "עכביה", "לדם", "[אבל]", "הכא", "אם", "איתא", "דהוי", "דם", "מאן", "עכביה"]

def context60bp16 : List String := ["ורבי", "אושעיא", "אמר", "אפילו", "בעלה", "בחטאת", "טהרותיה", "תלויות"]
def earlierStatusCertain (discoveryPrompt possibleDelay : Bool) := discoveryPrompt && possibleDelay
def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((context60bp16.drop 0).take 3 = ["ורבי", "אושעיא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 2).take 4 = ["אימר", "שמש", "עכביה", "לדם"]) ∧
    (earlierStatusCertain true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (soon : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 7 = ["הכא", "אם", "איתא", "דהוי", "דם", "מאן", "עכביה"]) ∧
    (earlierStatusCertain soon false = false) := by
  refine ⟨by decide, ?_⟩
  cases soon <;> decide

end Talmud.OshayaDelayedEvidence
