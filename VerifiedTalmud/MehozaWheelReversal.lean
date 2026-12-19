import VerifiedTalmud.Catalog
/-! 104a:26. Ameimar’s reasoning at 104a:25 relies on the absence of gardens or vacant plots in Meḥoza. Model that risk and the later observed use separately. The continuation on 104b:1 reports soaking flax. This use blocks the permission even in the absence of a garden. -/
namespace Talmud.MehozaWheelReversal
open Catalog

def words : List String := ["כיון", "דקא", "חזא", "דקא"]

def context104ap25 : List String := ["אמימר", "שרא", "למימלא", "בגילגלא", "במחוזא", "אמר", "מאי", "טעמא", "גזרו", "רבנן", "שמא", "ימלא", "לגינתו", "ולחורבתו", "הכא", "לא", "גינה", "איכא", "ולא", "חורבה", "איכא"]
def permitsWheel (gardenRisk flaxUse : Bool) := !(gardenRisk || flaxUse)
def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context104ap25.drop 0).take 1 = ["אמימר"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     (words.drop 0).take 4 = ["כיון", "דקא", "חזא", "דקא"]) ∧
    (permitsWheel false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (risk : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 0).take 4 = ["כיון", "דקא", "חזא", "דקא"]) ∧
    (permitsWheel risk true = false) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

end Talmud.MehozaWheelReversal
