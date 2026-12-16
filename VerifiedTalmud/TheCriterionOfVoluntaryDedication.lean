import VerifiedTalmud.Catalog
/-! 41b:10. The flags describe whether the intended offering can be brought as a voluntary vow or gift. Both routes are absent in the obligatory category. Vary only that route. If the gift route already establishes voluntary status, the classification is unchanged. -/
namespace Talmud.TheCriterionOfVoluntaryDedication
open Catalog

def words : List String := ["זה", "הכלל", "כל", "דבר", "שנידר", "ונידב", "השוחט", "לשמו", "אסור", "ושאינו", "נידר", "ונידב", "השוחט", "לשמו", "כשר:"]

abbrev disqualifies107 (vow gift : Bool) := vow || gift

theorem textualCase (v g : Bool) :
    ((words.drop 2).take 7 = ["כל", "דבר", "שנידר", "ונידב", "השוחט", "לשמו", "אסור"] ∧
     (words.drop 9).take 6 = ["ושאינו", "נידר", "ונידב", "השוחט", "לשמו", "כשר:"]) ∧
    (disqualifies107 v g = false ↔ v = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 4).take 2 = ["שנידר", "ונידב"] ∧
     (words.drop 9).take 3 = ["ושאינו", "נידר", "ונידב"]) ∧
    (disqualifies107 true g ≠ disqualifies107 false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheCriterionOfVoluntaryDedication
