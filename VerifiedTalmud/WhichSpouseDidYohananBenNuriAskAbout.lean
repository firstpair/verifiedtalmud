import VerifiedTalmud.Catalog
/-! 113b:10. If the husband’s case was clear, his question concerned the wife. The second flag selects the husband as subject of the question. The question then concerns the husband. Reversing which case was clear reverses the subject of inquiry. This paragraph leaves both possibilities open. -/
namespace Talmud.WhichSpouseDidYohananBenNuriAskAbout
open Catalog

def words : List String := ["א\"ר", "יוחנן", "בן", "נורי", "וכו':", "איבעיא", "להו", "רבי", "יוחנן", "בן", "נורי", "איש", "פשיטא", "ליה", "ואשה", "קמיבעיא", "ליה", "או", "דלמא", "אשה", "פשיטא", "ליה", "ואיש", "קמיבעיא", "ליה"]

abbrev questioned (husbandSettled aboutHusband : Bool) := husbandSettled != aboutHusband

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 7).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 11).take 6 = ["איש", "פשיטא", "ליה", "ואשה", "קמיבעיא", "ליה"]) ∧
    (questioned true false = true ∧ questioned true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 19).take 6 = ["אשה", "פשיטא", "ליה", "ואיש", "קמיבעיא", "ליה"]) ∧
    (questioned false h = !questioned true h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhichSpouseDidYohananBenNuriAskAbout
