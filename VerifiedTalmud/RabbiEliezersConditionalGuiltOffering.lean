import VerifiedTalmud.Catalog
/-! 18b:1. Assume two portions, one permitted and one forbidden, one per person. The second needs atonement exactly when the first took the permitted portion. Rabbi Eliezer allows the voluntary branch. If only the atoning use were available, changing the allocation would leave one of the two alternatives uncovered. -/
namespace Talmud.RabbiEliezersConditionalGuiltOffering
open Catalog

def words : List String := ["ר'", "אליעזר", "היא", "דאמר", "מתנדב", "אדם", "אשם", "תלוי", "בכל", "יום", "הילכך", "אמרינן", "ליה", "אייתי", "אשם", "תלוי", "ואתני", "אי", "אכל", "ראשון", "שומן", "הוא", "אכל", "חלב", "ליהוי", "כפרה", "ואי", "לא", "ליהוי", "נדבה"]

inductive Role171 where | atonement | voluntary deriving DecidableEq
open Role171
abbrev role171 (firstPermitted : Bool) := if firstPermitted then atonement else voluntary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 9 = ["אי", "אכל", "ראשון", "שומן", "הוא", "אכל", "חלב", "ליהוי", "כפרה"] ∧
     (words.drop 26).take 4 = ["ואי", "לא", "ליהוי", "נדבה"]) ∧
    ((role171 p = atonement ↔ p = true) ∧ (role171 p = voluntary ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 6 = ["מתנדב", "אדם", "אשם", "תלוי", "בכל", "יום"] ∧
     (words.drop 13).take 4 = ["אייתי", "אשם", "תלוי", "ואתני"]) ∧
    ((role171 p = atonement ∨ role171 p = voluntary) ∧ role171 p ≠ role171 (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RabbiEliezersConditionalGuiltOffering
