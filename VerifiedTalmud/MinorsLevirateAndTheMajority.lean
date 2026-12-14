import VerifiedTalmud.Catalog
/-! 119a:7–8. The flags record the possibility that the boy turns out a saris and that the girl turns out an aylonit. Either possibility forbids. Follow the majority of minors, who are not sarisim, and of girls, who are not aylonit, even though the majority is not before us. -/
namespace Talmud.MinorsLevirateAndTheMajority
open Catalog

def paragraph7 : List String := ["והרי", "קטן", "וקטנה", "דרובא", "דליתא", "קמן", "היא", "ואזלי", "רבנן", "בתר", "רובא", "דתניא", "קטן", "וקטנה", "לא", "חולצין", "ולא", "מייבמין", "דברי", "ר'", "מאיר", "אמרו", "לו", "לר'", "מאיר", "יפה", "אמרת", "שאין", "חולצין", "איש", "כתיב", "בפרשה", "ומקשינן", "אשה", "לאיש", "אלא", "מה", "טעם", "אין", "מייבמין"]
def paragraph8 : List String := ["אמר", "להם", "קטן", "שמא", "ימצא", "סריס", "קטנה", "שמא", "תמצא", "אילונית", "ונמצאו", "פוגעים", "בערוה", "ורבנן", "סברי", "זיל", "בתר", "רובא", "דקטנים", "ורוב", "קטנים", "לאו", "סריסי", "נינהו", "זיל", "בתר", "רוב", "קטנות", "ורוב", "קטנות", "לאו", "אילונית", "נינהו", "אלא", "מחוורתא", "מתניתין", "רבי", "מאיר", "היא"]

def words : List String := paragraph7 ++ paragraph8
abbrev meirAllows (mayBeSaris mayBeAylonit : Bool) := !(mayBeSaris || mayBeAylonit)
abbrev rabbisAllow (majorityNormal : Bool) := majorityNormal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 4 = ["דברי", "ר'", "מאיר", "אמרו"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 8 = ["קטן", "שמא", "ימצא", "סריס", "קטנה", "שמא", "תמצא", "אילונית"]) ∧
    (meirAllows true g = false ∧ meirAllows b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 6 = ["ורבנן", "סברי", "זיל", "בתר", "רובא", "דקטנים"]) ∧
    (rabbisAllow true = true ∧ meirAllows false false = rabbisAllow true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MinorsLevirateAndTheMajority
