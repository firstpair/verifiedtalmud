import VerifiedTalmud.Catalog
/-! 84a:9–10. The flags mark a cistern full of water and drawing from its top near the balcony. Rav Yitzḥak son of Rav Yehuda sets the mishna in a full cistern; when it is not full the balcony cannot reach it that way. The two flags are the cistern’s status when full and when lacking. Both the argument and its reversal assume the status cannot differ between the two states; they disagree only about which state sets it. -/
namespace Talmud.FullCisternForTheBalcony
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יצחק", "בריה", "דרב", "יהודה", "הכא", "בבור", "מלאה", "מים", "עסקינן", "והא", "חסרא"]
def paragraph10 : List String := ["כיון", "דכי", "מליא", "שריא", "כי", "חסרא", "נמי", "שריא", "אדרבה", "כיון", "דכי", "חסרא", "אסירא", "כי", "מליא", "נמי", "אסירא"]

def words : List String := paragraph9 ++ paragraph10
abbrev balconyUse (full drawnFromTop : Bool) := full && drawnFromTop
abbrev sameStatus (whenFull whenLacking : Bool) := whenFull == whenLacking

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 1).take 5 = ["רב", "יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 6).take 5 = ["הכא", "בבור", "מלאה", "מים", "עסקינן"]) ∧
    (balconyUse true true = true ∧ balconyUse false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 13).take 8 = ["כיון", "דכי", "מליא", "שריא", "כי", "חסרא", "נמי", "שריא"]) ∧
    (sameStatus x x = true ∧ sameStatus true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FullCisternForTheBalcony
