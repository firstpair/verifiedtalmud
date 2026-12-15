import VerifiedTalmud.Catalog
/-! 40a:6. Count testes and sacs separately and restrict this characterization to the examples. The reconstruction resolves the opening redundancy by exhibiting two distinct positive counts. -/
namespace Talmud.TwoDistinctDefectsInTheReconstructedClause
open Catalog

def words : List String := ["גמ׳", "השתא", "אין", "לו", "אלא", "ביצה", "אחת", "אמרת", "הוי", "מומא", "אין", "לו", "כלל", "מיבעיא", "חסורי", "מיחסרא", "והכי", "קתני", "אין", "לו", "שתי", "ביצים", "בשתי", "כיסין", "אלא", "בכיס", "אחד", "א\"נ", "שתי", "כיסין", "וביצה", "אחת", "הרי", "זה", "מום"]

abbrev cases55 (organs sacs : Nat) := (organs = 2 ∧ sacs = 1) ∨ (organs = 1 ∧ sacs = 2)

theorem textualCase (n m : Nat) :
    ((words.drop 18).take 9 = ["אין", "לו", "שתי", "ביצים", "בשתי", "כיסין", "אלא", "בכיס", "אחד"] ∧
     (words.drop 27).take 8 = ["א\"נ", "שתי", "כיסין", "וביצה", "אחת", "הרי", "זה", "מום"]) ∧
    (cases55 n m ↔ 0 < n ∧ 0 < m ∧ n+m = 3) := by
  refine ⟨by decide, ?_⟩
  unfold cases55
  omega

theorem consequence (n m : Nat) :
    ((words.drop 27).take 8 = ["א\"נ", "שתי", "כיסין", "וביצה", "אחת", "הרי", "זה", "מום"]) ∧
    (cases55 n m → n ≠ 0 ∧ n ≠ m) := by
  refine ⟨by decide, ?_⟩
  unfold cases55
  omega

end Talmud.TwoDistinctDefectsInTheReconstructedClause
