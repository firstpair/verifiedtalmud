import VerifiedTalmud.Catalog
/-! 59b:3. The flag says whether she stands. The Gemara asks. -/
namespace Talmud.StandingOrSitting
open Catalog

def words : List String := ["גמ׳", "מאי", "שנא", "עומדת", "דאמרינן", "מי", "רגלים", "הדור", "למקור", "ואייתי", "דם", "יושבת", "נמי", "נימא", "מי", "רגלים", "הדור", "למקור", "ואייתי", "דם"]

abbrev impure3529 (standing : Bool) : Bool := standing

theorem textualCase  :
    ((words.drop 1).take 3 = ["מאי", "שנא", "עומדת"]) ∧
    (impure3529 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 9 = ["יושבת", "נמי", "נימא", "מי", "רגלים", "הדור", "למקור", "ואייתי", "דם"]) ∧
    (impure3529 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingOrSitting
