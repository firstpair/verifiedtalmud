import VerifiedTalmud.Catalog
/-! 44b:5. A true flag marks fear shown by the bodily signs listed in the teaching. The verse grounds agreement where fear may dishearten others. Only fear without such signs stays open. -/
namespace Talmud.VisibleFearConcession
open Catalog

def words : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "שמע", "קול", "קרנות", "והרתיע", "הגפת", "תריסין", "והרתיע", "צחצוח", "חרבות", "ומים", "שותתין", "לו", "על", "ברכיו", "חוזר", "כמאן", "לימא", "רבי", "עקיבא", "היא", "ולא", "רבי", "יוסי", "הגלילי", "בהא", "אפי'", "ר'", "יוסי", "הגלילי", "מודה", "משום", "דכתיב", "(דברים", "כ,", "ח)", "ולא", "ימס", "את", "לבב", "אחיו", "כלבבו"]

abbrev disputed (visible : Bool) := !visible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 23).take 1 = ["עקיבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 27).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 32).take 3 = ["יוסי", "הגלילי", "מודה"]) ∧
    (disputed true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 40).take 6 = ["ולא", "ימס", "את", "לבב", "אחיו", "כלבבו"]) ∧
    (disputed a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VisibleFearConcession
