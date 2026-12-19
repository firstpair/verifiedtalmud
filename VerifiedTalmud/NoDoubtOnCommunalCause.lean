import VerifiedTalmud.Catalog
/-! 106a:6–7. Where. No doubt. -/
namespace Talmud.NoDoubtOnCommunalCause
open Catalog

def paragraph6 : List String := ["כי", "קא", "מסתפקא", "ליה", "(סימן", "יחי\"ד", "בגל\"ל", "לבונ\"ה", "בלו\"ג", "מקמצ\"ה)"]
def paragraph7 : List String := ["באה", "בגלל", "יחיד", "באה", "בגלל", "ציבור", "לא", "מסתפקא", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev doubt4783 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["כי", "קא", "מסתפקא", "ליה"]) ∧
    (doubt4783 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["באה", "בגלל", "יחיד", "באה", "בגלל", "ציבור", "לא", "מסתפקא", "ליה"]) ∧
    (doubt4783 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDoubtOnCommunalCause
