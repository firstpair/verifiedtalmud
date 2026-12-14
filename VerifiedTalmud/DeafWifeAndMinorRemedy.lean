import VerifiedTalmud.Catalog
/-! 110b:15–16. Remedy 1 is marrying and then divorcing with a bill of divorce. Remedy 2 is waiting until she is grown and then ḥalitza. The flag marks the deaf-mute wife. Record the inference as attributed. -/
namespace Talmud.DeafWifeAndMinorRemedy
open Catalog

def paragraph15 : List String := ["כיצד", "תקנתן", "אמר", "רב", "חסדא", "אמר", "רב", "כונס", "החרשת", "ומוציאה", "בגט", "וקטנה", "תמתין", "עד", "שתגדיל", "ותחלוץ"]
def paragraph16 : List String := ["אמר", "רב", "חסדא", "ש\"מ", "קסבר", "רב", "חרשת", "קנויה", "ומשויירת", "קטנה", "קנויה", "ואינה", "קנויה", "דאי", "ס\"ד", "חרשת", "קנויה", "ואינה", "קנויה", "קטנה", "קנויה", "ומשויירת", "חרשת", "אמאי", "כונס", "ומוציאה", "בגט"]

def words : List String := paragraph15 ++ paragraph16
abbrev remedy (deaf : Bool) : Nat := if deaf then 1 else 2
abbrev infersViewOf (p : Person) : Option Person := if p = «rav-chisda» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "כונס"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["כונס", "החרשת", "ומוציאה", "בגט"]) ∧
    (remedy d = 1 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["קסבר", "רב", "חרשת", "קנויה", "ומשויירת"]) ∧
    (infersViewOf «rav-chisda» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafWifeAndMinorRemedy
