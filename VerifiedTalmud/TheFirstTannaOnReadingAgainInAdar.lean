import VerifiedTalmud.Catalog
/-! 6b:15. The opening question lists three positions. The following rule belongs to the first tanna. The two named alternatives follow the identities used at 6b.24–25. Within the first tanna’s stated comparison, the scroll reading is the exception when both Adars occur. -/
namespace Talmud.TheFirstTannaOnReadingAgainInAdar
open Catalog

def words : List String := ["מני", "מתני'", "לא", "תנא", "קמא", "ולא", "ר'", "אליעזר", "ברבי", "יוסי", "ולא", "רשב\"ג", "דתניא", "קראו", "את", "המגילה", "באדר", "הראשון", "ונתעברה", "השנה", "קורין", "אותה", "באדר", "השני", "שכל", "מצות", "שנוהגות", "בשני", "נוהגות", "בראשון", "חוץ", "ממקרא", "מגילה"]

abbrev firstCounts116 (scroll added : Bool) := !(scroll && added)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 6).take 4 = ["ר'", "אליעזר", "ברבי", "יוסי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 10 = ["לא", "תנא", "קמא", "ולא", "ר'", "אליעזר", "ברבי", "יוסי", "ולא", "רשב\"ג"] ∧
     (words.drop 13).take 11 = ["קראו", "את", "המגילה", "באדר", "הראשון", "ונתעברה", "השנה", "קורין", "אותה", "באדר", "השני"]) ∧
    (firstCounts116 true false = true ∧ firstCounts116 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 9 = ["שכל", "מצות", "שנוהגות", "בשני", "נוהגות", "בראשון", "חוץ", "ממקרא", "מגילה"]) ∧
    (firstCounts116 s true = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheFirstTannaOnReadingAgainInAdar
