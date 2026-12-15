import VerifiedTalmud.Catalog
/-! 42a:21–22. The fallen leaves are detached but the tree from which the vegetables might benefit remains standing. Test the distinction about the principal object. Passing this test alone does not establish permission. -/
namespace Talmud.YoseisFallingLeavesInTheRainySeason
open Catalog

def paragraph21 : List String := ["איתיביה", "רבי", "יוסי", "אומר", "אף", "לא", "ירקות", "בימות", "הגשמים", "מפני", "שהנבייה", "נושרת", "עליהן", "אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]
def paragraph22 : List String := ["שאני", "התם", "דעיקר", "עבודת", "כוכבים", "קיימת"]

def words : List String := paragraph21 ++ paragraph22
abbrev teacher := «rabbi-yose-b-chalafta»
abbrev analogy (detached intactSource : Bool) := detached && !intactSource

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 8 = ["רבי", "יוסי", "אומר", "אף", "לא", "ירקות", "בימות", "הגשמים"] ∧
     (words.drop 9).take 4 = ["מפני", "שהנבייה", "נושרת", "עליהן"]) ∧
    (teacher = «rabbi-yose-b-chalafta» ∧ analogy true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 5 = ["תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"] ∧
     (words.drop 19).take 6 = ["שאני", "התם", "דעיקר", "עבודת", "כוכבים", "קיימת"]) ∧
    (analogy d i ≠ d ↔ d = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.YoseisFallingLeavesInTheRainySeason
