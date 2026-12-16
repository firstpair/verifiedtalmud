import VerifiedTalmud.Catalog
/-! 29b:6–8. Use two different features for the immersed person and the earthen vessel. The later objection counts the presence of some severity in each. Yohanan ben Zakkai rejects the objection from different severities. If each feature occurs on only one side, no common severity follows from these features. -/
namespace Talmud.DistinctStringenciesInTheCommonGroundArgument
open Catalog

def paragraph6 : List String := ["וחוזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמותרין", "בחולין", "ופוסלין", "בתרומה", "כל", "שכן", "ככר", "שני", "שפוסל", "בחולין", "דפוסל", "בתרומה"]
def paragraph7 : List String := ["ודור", "אחר", "פריך", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "חמור"]
def paragraph8 : List String := ["ורבן", "יוחנן", "בן", "זכאי", "צד", "חמור", "לא", "פריך"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev strict125 (a b : Bool) := a || b
abbrev common125 (a b c d : Bool) := (a && c) || (b && d)

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 39).take 4 = ["ורבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 2).take 10 = ["לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה"] ∧
     (words.drop 27).take 3 = ["ודור", "אחר", "פריך"] ∧
     (words.drop 34).take 5 = ["שכן", "יש", "בהן", "צד", "חמור"]) ∧
    (strict125 true false = true ∧ strict125 false true = true ∧ common125 true false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 39).take 8 = ["ורבן", "יוחנן", "בן", "זכאי", "צד", "חמור", "לא", "פריך"]) ∧
    (common125 a b (!a) (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DistinctStringenciesInTheCommonGroundArgument
