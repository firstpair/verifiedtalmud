import VerifiedTalmud.Catalog
/-! 84a:22–23. The flags mark that the father waives and that he will compensate the child himself when he grows up. Because he will compensate, the child does not lose. The flags mark that the damage is assessed as for a slave and that the injured party seized the money. Rava himself says such damage is not collected in Babylonia; it is assessed for the case where he seizes it. -/
namespace Talmud.OxBitTheChildsHand
open Catalog

def paragraph22 : List String := ["אמר", "להו", "אבוה", "דינוקא", "לא", "בעינא", "דזילא", "ביה", "מילתא", "אמרו", "ליה", "והא", "קא", "מחייבת", "ליה", "לינוקא", "אמר", "להו", "לכי", "גדיל", "מפייסנא", "ליה", "מדידי"]
def paragraph23 : List String := ["ההוא", "תורא", "דאלס", "ידיה", "דינוקא", "אתא", "לקמיה", "דרבא", "אמר", "להו", "זילו", "שיימוהו", "כעבדא", "אמרו", "ליה", "והא", "מר", "הוא", "דאמר", "כל", "הנישום", "כעבד", "אין", "גובין", "אותו", "בבבל", "אמר", "להו", "לא", "צריכא", "דאי", "תפס"]

def words : List String := paragraph22 ++ paragraph23
abbrev childLoses (fatherWaives fatherCompensates : Bool) : Bool := fatherWaives && !fatherCompensates
abbrev collectInBabylon (assessedAsSlave seized : Bool) : Bool := !assessedAsSlave || seized

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 1 = ["דרבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["לכי", "גדיל", "מפייסנא", "ליה", "מדידי"]) ∧
    (childLoses w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 3 = ["זילו", "שיימוהו", "כעבדא"]) ∧
    (collectInBabylon a s = true ↔ a = false ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.OxBitTheChildsHand
