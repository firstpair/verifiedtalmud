import VerifiedTalmud.Catalog
/-! 73a:1. After an interval of walking with support, the causal connection between illnesses awaits an assessment. None denotes no finding yet. For immediate relapse without that interval, the passage takes continuity as given even without a finding. -/
namespace Talmud.WalkingWithSupportAndTheNeedForAssessment
open Catalog

def words : List String := ["והא", "קמ\"ל", "דהלך", "על", "משענתו", "הוא", "דבעינן", "אומדנא", "אידך", "אומדנא", "נמי", "לא", "בעינן"]

abbrev assessment116 (walked : Bool) (finding : Option Bool) := if walked then finding else some true

theorem textualCase  :
    ((words.drop 2).take 6 = ["דהלך", "על", "משענתו", "הוא", "דבעינן", "אומדנא"]) ∧
    (assessment116 true none = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["אידך", "אומדנא", "נמי", "לא", "בעינן"]) ∧
    (assessment116 false none = some true ∧ assessment116 true (some false) = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingWithSupportAndTheNeedForAssessment
