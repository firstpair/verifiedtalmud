import VerifiedTalmud.Catalog
/-! 9a:1–2. Count the explicit word for priest in the paired clauses across these two paragraphs. The opening fragment continues a comparison from the previous folio. Count the repeated connector introducing each consequence and subtract the three explicit priest clauses. This is a count of wording, not of implied agency. -/
namespace Talmud.PriestlyActionsInTheSequenceOfCorrespondences
open Catalog

def paragraph1 : List String := ["פניה", "מוריקות", "היא", "כחלה", "לו", "עיניה", "לפיכך", "עיניה", "בולטות", "היא", "קלעה", "לו", "את", "שערה", "לפיכך", "כהן", "סותר", "את", "שערה", "היא", "הראתה", "לו", "באצבע", "לפיכך", "ציפורניה", "נושרות", "היא", "חגרה", "לו", "בצילצול", "לפיכך", "כהן", "מביא", "חבל", "המצרי", "וקושר", "לה", "למעלה", "מדדיה", "היא", "פשטה", "לו", "את", "יריכה", "לפיכך", "יריכה", "נופלת"]
def paragraph2 : List String := ["היא", "קיבלתו", "על", "כריסה", "לפיכך", "בטנה", "צבה", "היא", "האכילתו", "מעדני", "עולם", "לפיכך", "קרבנה", "מאכל", "בהמה", "היא", "השקתהו", "יין", "משובח", "בכוסות", "משובחים", "לפיכך", "כהן", "משקה", "מים", "המרים", "במקידה", "של", "חרש"]

def words : List String := paragraph1 ++ paragraph2
abbrev repeated1600 (token : String) := (words.filter (· == token)).length

theorem textualCase  :
    ((words.drop 9).take 10 = ["היא", "קלעה", "לו", "את", "שערה", "לפיכך", "כהן", "סותר", "את", "שערה"] ∧
     (words.drop 26).take 9 = ["היא", "חגרה", "לו", "בצילצול", "לפיכך", "כהן", "מביא", "חבל", "המצרי"] ∧
     (words.drop 62).take 11 = ["היא", "השקתהו", "יין", "משובח", "בכוסות", "משובחים", "לפיכך", "כהן", "משקה", "מים", "המרים"]) ∧
    (repeated1600 "כהן" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["לפיכך", "ציפורניה", "נושרות"] ∧
     (words.drop 51).take 3 = ["לפיכך", "בטנה", "צבה"] ∧
     (words.drop 58).take 4 = ["לפיכך", "קרבנה", "מאכל", "בהמה"]) ∧
    (repeated1600 "לפיכך" = 8 ∧ repeated1600 "לפיכך" - repeated1600 "כהן" = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestlyActionsInTheSequenceOfCorrespondences
