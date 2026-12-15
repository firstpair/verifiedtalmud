import VerifiedTalmud.Catalog
/-! 44a:1–2. Under the proposed chronology the period alone selects a single destination. Fix the period at the time of the Temple. The final answer varies location between Temple and provinces. -/
namespace Talmud.TempleMountAndSynagogueInOneEra
open Catalog

def paragraph1 : List String := ["אמרי", "לדידהו", "נמי", "לא", "דחי", "ואלא", "קשיא", "הני", "תרתי", "דתנא", "חדא", "כל", "העם", "מוליכין", "את", "לולביהן", "להר", "הבית", "ותני'", "אידך", "לבית", "הכנסת", "ומתרצינן", "כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]
def paragraph2 : List String := ["לא", "אידי", "ואידי", "בזמן", "שבית", "המקדש", "קיים", "ולא", "קשיא", "כאן", "במקדש", "כאן", "בגבולין"]

def words : List String := paragraph1 ++ paragraph2
abbrev byEra66 (standing : Bool) := if standing then "mount" else "synagogue"
abbrev byPlace66 (atTemple : Bool) := if atTemple then "mount" else "synagogue"

theorem textualCase (e : Bool) :
    ((words.drop 16).take 2 = ["להר", "הבית"] ∧
     (words.drop 20).take 2 = ["לבית", "הכנסת"] ∧
     (words.drop 23).take 11 = ["כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]) ∧
    (¬ (byEra66 e = "mount" ∧ byEra66 e = "synagogue")) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 35).take 6 = ["אידי", "ואידי", "בזמן", "שבית", "המקדש", "קיים"] ∧
     (words.drop 43).take 4 = ["כאן", "במקדש", "כאן", "בגבולין"]) ∧
    (byPlace66 true = byEra66 true ∧ byPlace66 false = "synagogue" ∧ byPlace66 false ≠ byEra66 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleMountAndSynagogueInOneEra
