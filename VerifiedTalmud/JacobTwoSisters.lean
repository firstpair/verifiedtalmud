import VerifiedTalmud.Catalog
/-! 10a:3–4. Two sisters. Not found. -/
namespace Talmud.JacobTwoSisters
open Catalog

def paragraph3 : List String := ["אי", "יעקב", "ב'", "אחיות", "אנס", "אחותה", "שהיא", "יבמתה", "משכחת", "לה", "האסורה", "לזה", "מותרת", "לזה", "לא", "משכחת"]
def paragraph4 : List String := ["ואי", "ב'", "נכריות", "אנס", "האסורה", "לזה", "מותרת", "לזה", "משכחת", "לה", "אחותה", "שהיא", "יבמתה", "לא", "משכחת", "לה"]

def words : List String := paragraph3 ++ paragraph4
abbrev found4869 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 0).take 2 = ["אי", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     (words.drop 0).take 4 = ["אי", "יעקב", "ב'", "אחיות"]) ∧
    (found4869 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     (words.drop 26).take 6 = ["אחותה", "שהיא", "יבמתה", "לא", "משכחת", "לה"]) ∧
    (found4869 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JacobTwoSisters
