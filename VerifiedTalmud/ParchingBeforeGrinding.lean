import VerifiedTalmud.Catalog
/-! 66b:1–2. Insert the intervening phrase with fire in the order explained by the baraita. Limit the comparison to the four words under discussion and separate after the fire phrase. -/
namespace Talmud.ParchingBeforeGrinding
open Catalog

def paragraph1 : List String := ["אין", "אור", "לשון", "קלי", "אלא", "דבר", "אחר", "(הא", "כיצד", "וכו')", "אין", "לשון", "קלי", "אלא", "דבר", "(אחר)", "קליל", "הא", "כיצד", "אבוב", "של", "קליות", "היה", "שם", "והיה", "מנוקב", "ככברה", "כדי", "שתהא", "האור", "שולטת", "בכולו"]
def paragraph2 : List String := ["אביב", "קלוי", "גרש", "איני", "יודע", "אם", "אביב", "קלוי", "אם", "גרש", "קלוי", "כשהוא", "אומר", "באש", "הפסיק", "הענין"]

def words : List String := paragraph1 ++ paragraph2
abbrev wordsInOrder := ["אביב", "קלוי", "באש", "גרש"]
abbrev firstClause := wordsInOrder.take 3
abbrev secondClause := wordsInOrder.drop 3

theorem textualCase  :
    ((words.drop 37).take 6 = ["אם", "אביב", "קלוי", "אם", "גרש", "קלוי"] ∧
     (words.drop 43).take 5 = ["כשהוא", "אומר", "באש", "הפסיק", "הענין"]) ∧
    ("אביב" ∈ firstClause ∧ "קלוי" ∈ firstClause ∧ "גרש" ∉ firstClause) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 5 = ["כשהוא", "אומר", "באש", "הפסיק", "הענין"]) ∧
    (firstClause.getLast? = some "באש" ∧ secondClause = ["גרש"] ∧ "קלוי" ∉ secondClause) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParchingBeforeGrinding
