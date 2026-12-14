import VerifiedTalmud.Catalog
/-! 29a:13–14. The third flag marks that most of the body has emerged, whatever the manner of birth. The first flag marks a normal presentation and the second that the head has emerged. -/
namespace Talmud.MajorityAndHeadAtBirth
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רב", "זביד", "מכלל", "דבמסורס", "רובו", "נמי", "לא", "פוטר", "הא", "קי\"ל", "דרובו", "ככולו"]
def paragraph14 : List String := ["אלא", "אמר", "רב", "זביד", "הכי", "קאמר", "יצא", "מחותך", "ומסורס", "משיצא", "רובו", "הרי", "זה", "כילוד", "הא", "כתקנו", "הראש", "פוטר", "רבי", "יוסי", "אומר", "משיצא", "כתקנו", "לחיים"]

def words : List String := paragraph13 ++ paragraph14
abbrev born (normal head majority : Bool) := majority || (normal && head)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (n h : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 2 = ["דרובו", "ככולו"]) ∧
    (born n h true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

theorem consequence (n h : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 4 = ["הא", "כתקנו", "הראש", "פוטר"]) ∧
    (born n h false = true ↔ n = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

end Talmud.MajorityAndHeadAtBirth
