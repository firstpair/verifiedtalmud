import VerifiedTalmud.Catalog
/-! 7b:12. For the Rabbis a risk of double collection supplies a separate ground to withhold this document. Rabbi Yosei does not invoke a possible second marriage contract. The predicate isolates this ground alone. -/
namespace Talmud.ConcernAboutTwoMarriageContracts
open Catalog

def words : List String := ["רבינא", "אמר", "לעולם", "איפוך", "קמייתא", "וטעמא", "דרבנן", "הכא", "משום", "דחיישינן", "לשתי", "כתובות", "ורבי", "יוסי", "לשתי", "כתובות", "לא", "חייש"]

abbrev withhold231 (rabbis duplicateRisk : Bool) := rabbis && duplicateRisk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["רבינא", "אמר", "לעולם", "איפוך", "קמייתא"] ∧
     (words.drop 5).take 7 = ["וטעמא", "דרבנן", "הכא", "משום", "דחיישינן", "לשתי", "כתובות"]) ∧
    (withhold231 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 6 = ["ורבי", "יוסי", "לשתי", "כתובות", "לא", "חייש"]) ∧
    (withhold231 false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ConcernAboutTwoMarriageContracts
