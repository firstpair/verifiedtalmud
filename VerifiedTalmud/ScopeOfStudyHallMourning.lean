import VerifiedTalmud.Catalog
/-! 22b:23. Use zero for the scholar’s own hall, one for another local hall and two for elsewhere. Rank the offices in the order given. The third rank includes every represented location, including halls outside the city. -/
namespace Talmud.ScopeOfStudyHallMourning
open Catalog

def words : List String := ["ת\"ר", "חכם", "שמת", "בית", "מדרשו", "בטל", "אב", "ב\"ד", "שמת", "כל", "בתי", "מדרשות", "שבעירו", "בטילין", "ונכנסין", "לביהכ\"נ", "ומשנין", "את", "מקומן", "היושבין", "בצפון", "יושבין", "בדרום", "היושבין", "בדרום", "יושבין", "בצפון", "נשיא", "שמת", "בתי", "מדרשות", "כולן", "בטילין", "ובני", "הכנסת", "נכנסין", "לבית", "הכנסת"]

abbrev suspended148 (office distance : Nat) := distance ≤ office

theorem textualCase (d : Nat) :
    ((words.drop 1).take 5 = ["חכם", "שמת", "בית", "מדרשו", "בטל"] ∧
     (words.drop 6).take 8 = ["אב", "ב\"ד", "שמת", "כל", "בתי", "מדרשות", "שבעירו", "בטילין"]) ∧
    ((suspended148 1 d ∧ ¬ suspended148 0 d) ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold suspended148; omega

theorem consequence (d : Nat) :
    ((words.drop 27).take 6 = ["נשיא", "שמת", "בתי", "מדרשות", "כולן", "בטילין"]) ∧
    (d ≤ 2 → suspended148 2 d ∧ (¬ suspended148 1 d ↔ d = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold suspended148; omega

end Talmud.ScopeOfStudyHallMourning
