import VerifiedTalmud.Catalog
/-! 125b:10. The inference permits the tied branch and excludes the untied one. It records the initial reading of the mishna. The final clause raises the possibility with “let us say”. The last four tokens frame a question, so no disagreement is concluded here. -/
namespace Talmud.TheTiedVineBranchInference
open Catalog

def words : List String := ["זמורה", "שהיא", "קשורה", "כו':", "קשורה", "אין", "לא", "קשורה", "לא", "לימא", "מתניתין", "דלא", "כרשב\"ג"]

abbrev inferred (tied : Bool) := tied

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 3 = ["זמורה", "שהיא", "קשורה"] ∧
     (words.drop 4).take 5 = ["קשורה", "אין", "לא", "קשורה", "לא"]) ∧
    (inferred true = true ∧ inferred false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 4 = ["לימא", "מתניתין", "דלא", "כרשב\"ג"]) ∧
    ((words.reverse.take 4).reverse = ["לימא","מתניתין","דלא","כרשב\"ג"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTiedVineBranchInference
