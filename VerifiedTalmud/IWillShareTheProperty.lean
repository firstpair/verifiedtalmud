import VerifiedTalmud.Catalog
/-! 81b:4–5. The flag says whether the motive was property. To share the property. -/
namespace Talmud.IWillShareTheProperty
open Catalog

def paragraph4 : List String := ["ההוא", "גברא", "דנפלה", "ליה", "יבמה", "בפומבדיתא", "בעי", "אחוה", "למפסלה", "לה", "בגיטא", "מיניה"]
def paragraph5 : List String := ["א\"ל", "מאי", "דעתיך", "משום", "נכסי", "אנא", "בנכסי", "פליגנא", "לך"]

def words : List String := paragraph4 ++ paragraph5
abbrev motive3352 (property : Bool) : Bool := property

theorem textualCase  :
    ((words.drop 6).take 6 = ["בעי", "אחוה", "למפסלה", "לה", "בגיטא", "מיניה"]) ∧
    (motive3352 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אנא", "בנכסי", "פליגנא", "לך"]) ∧
    (motive3352 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IWillShareTheProperty
