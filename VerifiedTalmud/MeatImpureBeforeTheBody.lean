import VerifiedTalmud.Catalog
/-! 101a:11–12. The flags say an inclusive prohibition takes effect and that the body became impure first. The Rabbis accept the inclusive prohibition: liable for every pure piece, so also for this impure piece. He does not accept the inclusive prohibition, so when the meat was impure first he is not liable for the impurity of the body. -/
namespace Talmud.MeatImpureBeforeTheBody
open Catalog

def paragraph11 : List String := ["כי", "פליגי", "בנטמא", "בשר", "ואח\"כ", "נטמא", "הגוף", "רבנן", "אית", "להו", "איסור", "כולל", "דמגו", "דמיחייב", "אחתיכות", "טהורות", "דעלמא", "מיחייב", "נמי", "אחתיכה", "טמאה"]
def paragraph12 : List String := ["ורבי", "יוסי", "הגלילי", "לית", "ליה", "איסור", "כולל", "דמגו", "לא", "אמרינן"]

def words : List String := paragraph11 ++ paragraph12
abbrev liableForBodyImpurity (inclusiveRule bodyFirst : Bool) : Bool := bodyFirst || inclusiveRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 21).take 4 = ["ורבי", "יוסי", "הגלילי", "לית"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 5 = ["רבנן", "אית", "להו", "איסור", "כולל"]) ∧
    (liableForBodyImpurity true false = true ∧ liableForBodyImpurity i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 7 = ["ורבי", "יוסי", "הגלילי", "לית", "ליה", "איסור", "כולל"]) ∧
    (liableForBodyImpurity false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatImpureBeforeTheBody
