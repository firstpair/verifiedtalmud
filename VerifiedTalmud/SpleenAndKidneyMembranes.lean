import VerifiedTalmud.Catalog
/-! 93a:12–15. A true flag marks the part opposite the thick end. The Hebrew names no catalog person without a namesake here. A true flag marks the upper membrane and a false flag the lower. The paragraph does not say which of the two carries liability. -/
namespace Talmud.SpleenAndKidneyMembranes
open Catalog

def paragraph12 : List String := ["איני", "והאמר", "רב", "המנונא", "תנא", "קרום", "שעל", "הטחול", "אסור", "ואין", "חייבים", "עליו", "היכי", "דמי", "אילימא", "שעל", "הדד", "אמאי", "אין", "חייבין", "עליו", "אלא", "דכוליה", "אמר", "ליה", "אי", "תניא", "תניא"]
def paragraph13 : List String := ["גופא", "אמר", "רב", "המנונא", "תנא", "קרום", "שעל", "הטחול", "אסור", "ואין", "חייבין", "עליו", "קרום", "שעל", "גבי", "כוליא", "אסור", "ואין", "חייבין", "עליו", "והתניא", "חייבין", "עליו"]
def paragraph14 : List String := ["טחול", "אטחול", "לא", "קשיא", "הא", "כנגד", "הדד", "הא", "שלא", "כנגד", "הדד"]
def paragraph15 : List String := ["כוליא", "אכוליא", "נמי", "לא", "קשיא", "הא", "בעילאה", "הא", "בתתאה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev liable (oppositeTeat : Bool) := oppositeTeat

theorem textualCase (o : Bool) :
    ((words.drop 33).take 7 = ["קרום", "שעל", "הטחול", "אסור", "ואין", "חייבין", "עליו"] ∧
     (words.drop 55).take 7 = ["הא", "כנגד", "הדד", "הא", "שלא", "כנגד", "הדד"]) ∧
    (liable o = false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 40).take 8 = ["קרום", "שעל", "גבי", "כוליא", "אסור", "ואין", "חייבין", "עליו"] ∧
     (words.drop 67).take 4 = ["הא", "בעילאה", "הא", "בתתאה"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SpleenAndKidneyMembranes
