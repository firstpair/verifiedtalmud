import VerifiedTalmud.Catalog
/-! 1:1:11. The passage takes the wording about males to exclude women from the particular obligation of the appearance offering. Hold the cited class condition false and vary the other exemptions. The opening mishna lists further exemptions. Membership is necessary in this test but does not remove those exemptions. The earlier discussion distinguishes personal attendance. -/
namespace Talmud.TheScopeOfTheAppearanceClause
open Catalog

def words : List String := ["נָשִׁים.", "כָּל", "זְכוּרְךָ.", "פְּרָט", "לְנָשִׁים."]

abbrev liable1025 (inClass otherExemption : Bool) := inClass && !otherExemption

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["נָשִׁים.", "כָּל", "זְכוּרְךָ.", "פְּרָט", "לְנָשִׁים."]) ∧
    (liable1025 false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 1).take 2 = ["כָּל", "זְכוּרְךָ."]) ∧
    (liable1025 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheScopeOfTheAppearanceClause
