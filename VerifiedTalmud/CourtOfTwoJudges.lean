import VerifiedTalmud.Catalog
/-! 6a:1. On every view their judgment is not a judgment. The argument counts the judges. Rabban Shimon ben Gamliel of the baraita is taken as the second of that name. You are setting one Amora against another; on Rabbi Abbahu’s view three is the minimum. -/
namespace Talmud.CourtOfTwoJudges
open Catalog

def words : List String := ["וכי", "תימא", "פליגי", "רבנן", "עליה", "דרשב\"ג", "והאמר", "רבי", "אבהו", "שנים", "שדנו", "לדברי", "הכל", "אין", "דיניהם", "דין", "גברא", "אגברא", "קא", "רמית"]

abbrev isJudgment (judges : Nat) : Bool := 3 ≤ judges

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 1 = ["דרשב\"ג"]) else
  if p = «rabbi-abahu» then decide ((words.drop 7).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["שנים", "שדנו", "לדברי", "הכל", "אין", "דיניהם", "דין"]) ∧
    (isJudgment 2 = false ∧ isJudgment 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 4 = ["גברא", "אגברא", "קא", "רמית"]) ∧
    (isJudgment n = true ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [isJudgment]

end Talmud.CourtOfTwoJudges
