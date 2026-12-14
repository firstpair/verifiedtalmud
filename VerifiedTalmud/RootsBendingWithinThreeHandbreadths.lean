import VerifiedTalmud.Catalog
/-! 100a:2–3. The flags mark roots now within three handbreadths, coming from above three, and Rav Sheshet’s rule that origin decides. Under his rule only roots that are low and did not come down from the forbidden height may be used. -/
namespace Talmud.RootsBendingWithinThreeHandbreadths
open Catalog

def paragraph2 : List String := ["שרשיו", "גבוהין", "מן", "הארץ", "וכו':", "איתמר", "שרשי", "אילן", "הבאין", "מלמעלה", "משלשה", "לתוך", "שלשה", "רבה", "אמר", "מותר", "להשתמש", "בהן", "רב", "ששת", "אמר", "אסור", "להשתמש", "בהן"]
def paragraph3 : List String := ["רבה", "אמר", "מותר", "להשתמש", "בהן", "דכל", "פחות", "מג'", "דארעא", "ארעא", "היא", "רב", "ששת", "אמר", "אסור", "להשתמש", "בהן", "דכיון", "דמכח", "איסור", "קאתי", "אסורין"]

def words : List String := paragraph2 ++ paragraph3
abbrev usable (withinThree fromAbove forbidByOrigin : Bool) := withinThree && !(forbidByOrigin && fromAbove)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 13).take 2 = ["רבה", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 3 = ["רב", "ששת", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 7 = ["שרשי", "אילן", "הבאין", "מלמעלה", "משלשה", "לתוך", "שלשה"]) ∧
    (usable w true false = w ∧ usable w true true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 41).take 5 = ["דכיון", "דמכח", "איסור", "קאתי", "אסורין"]) ∧
    (usable w f true = (w && !f)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.RootsBendingWithinThreeHandbreadths
