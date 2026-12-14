import VerifiedTalmud.Catalog
/-! 10a:11. Persia is described as the builder and Rome as the destroyer. The objection needs both descriptions. He appeals to a royal decree. Rav Kahana, who asks together with Rav Asi, is not modeled because of namesakes. -/
namespace Talmud.BuildersAndDestroyers
open Catalog

def words : List String := ["אמר", "רב", "עתידה", "פרס", "שתפול", "ביד", "רומי", "אמרו", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "בנויי", "ביד", "סתורי", "אמר", "להו", "אין", "גזירת", "מלך", "היא", "איכא", "דאמרי", "אמר", "(ליה)", "אינהו", "נמי", "הא", "קא", "סתרי", "בי", "כנישתא"]

abbrev fitting (loserBuilt victorDestroyed : Bool) := !(loserBuilt && victorDestroyed)
abbrev outcome (decree fits : Bool) := decree || fits

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "עתידה"]) else
  if p = «rav-assi» then decide ((words.drop 12).take 1 = ["אסי"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 14).take 3 = ["בנויי", "ביד", "סתורי"]) ∧
    (fitting b d = false ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 19).take 4 = ["אין", "גזירת", "מלך", "היא"]) ∧
    (outcome true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BuildersAndDestroyers
