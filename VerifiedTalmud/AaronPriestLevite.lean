import VerifiedTalmud.Catalog
/-! 102a:7. The pair records whether the addressee and then his brother Aaron is priest. The addressee is Moses in the verse, though he is not named in this paragraph. A true flag marks the exchange of roles that Rabbi Shimon ben Yoḥai reads as the mark of anger. -/
namespace Talmud.AaronPriestLevite
open Catalog

def words : List String := ["ר\"ש", "בן", "יוחי", "אומר", "אף", "זה", "נאמר", "בו", "רושם", "שנאמר", "(שמות", "ד,", "יד)", "הלא", "אהרן", "אחיך", "הלוי", "והלא", "כהן", "הוא", "הכי", "קאמר", "אני", "אמרתי", "אתה", "כהן", "והוא", "לוי", "עכשיו", "הוא", "כהן", "ואתה", "לוי"]

abbrev roles (swapped : Bool) : Bool × Bool := (!swapped, swapped)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 14).take 1 = ["אהרן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 6 = ["אני", "אמרתי", "אתה", "כהן", "והוא", "לוי"]) ∧
    (roles false = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 5 = ["עכשיו", "הוא", "כהן", "ואתה", "לוי"]) ∧
    (roles s = (false, true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AaronPriestLevite
