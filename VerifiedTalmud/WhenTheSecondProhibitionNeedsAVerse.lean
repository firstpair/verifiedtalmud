import VerifiedTalmud.Catalog
/-! 102a:3–4. Treat wider scope as evidence of greater stringency. Assume the second prohibition can take effect by this argument only when stricter. The tannaitic comparison pairs Rabbi Yehuda with Rabbi Elazar. The latter rejects the inference even with greater stringency. -/
namespace Talmud.WhenTheSecondProhibitionNeedsAVerse
open Catalog

def paragraph3 : List String := ["ור'", "יהודה", "למה", "ליה", "קרא", "ליתי", "איסור", "אבר", "ליחול", "על", "איסור", "טומאה", "שכן", "איסורו", "נוהג", "בבני", "נח"]
def paragraph4 : List String := ["אין", "הכי", "נמי", "וכי", "איצטריך", "קרא", "לרבי", "אלעזר"]

def words : List String := paragraph3 ++ paragraph4
abbrev needsVerse (allowsStronger stricter : Bool) := !(allowsStronger && stricter)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ור'", "יהודה"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 23).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 5).take 12 = ["ליתי", "איסור", "אבר", "ליחול", "על", "איסור", "טומאה", "שכן", "איסורו", "נוהג", "בבני", "נח"]) ∧
    (needsVerse true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 17).take 8 = ["אין", "הכי", "נמי", "וכי", "איצטריך", "קרא", "לרבי", "אלעזר"]) ∧
    (needsVerse false true = true ∧ needsVerse true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenTheSecondProhibitionNeedsAVerse
