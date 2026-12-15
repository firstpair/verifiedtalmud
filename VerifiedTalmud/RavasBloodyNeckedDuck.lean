import VerifiedTalmud.Catalog
/-! 28a:14–15. Pinching cuts through the spine and nape, which a knife at the throat does not. The first flag says the act is pinching, the second that it breaks the spine and nape; only then does the case differ. A duck came for slaughter with its neck filthy with blood, and no one knew whether its windpipe was severed or its gullet perforated. The first flag says the neck was bloody, the second that the cause was known; only an unknown cause raises Rava’s question. -/
namespace Talmud.RavasBloodyNeckedDuck
open Catalog

def paragraph14 : List String := ["מאי", "הוי", "עלה", "מאי", "הוי", "עלה", "כדקאמרת", "דלמא", "שאני", "התם", "דאיכא", "שדרה", "ומפרקת"]
def paragraph15 : List String := ["מאי", "ת\"ש", "דההוא", "בר", "אווזא", "דהוה", "בי", "רבא", "אתא", "כי", "ממסמס", "קועיה", "דמא", "אמר", "רבא", "היכי", "נעביד"]

def words : List String := paragraph14 ++ paragraph15
abbrev pinchingDiffers (pinching spineAndNape : Bool) : Bool := pinching && spineAndNape
abbrev doubtfulTereifa (neckBloody causeKnown : Bool) : Bool := neckBloody && !causeKnown

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 3 = ["אמר", "רבא", "היכי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["דלמא", "שאני", "התם", "דאיכא", "שדרה", "ומפרקת"]) ∧
    (pinchingDiffers true true = true ∧ pinchingDiffers p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["אתא", "כי", "ממסמס", "קועיה", "דמא"]) ∧
    (doubtfulTereifa true false = true ∧ doubtfulTereifa n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RavasBloodyNeckedDuck
