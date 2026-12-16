import VerifiedTalmud.Catalog
/-! 3a:1. Fix fulfillment of the seven commandments. Compare the opening denial with the later positive but lesser reward in paragraph three. They cannot describe the same quantity literally. The next two paragraphs challenge and qualify this statement. The comparison denies equality with the commanded reward while preserving a positive reward. Units encode order only. -/
namespace Talmud.TheProvisionalDenialOfReward
open Catalog

def words : List String := ["לומר", "שאף", "על", "פי", "שמקיימין", "אותן", "אין", "מקבלין", "עליהם", "שכר"]

abbrev literal457 (reward : Nat) := reward = 0
abbrev qualified457 (reward commanded : Nat) := 0 < reward ∧ reward < commanded

theorem textualCase (r c : Nat) :
    ((words.drop 0).take 6 = ["לומר", "שאף", "על", "פי", "שמקיימין", "אותן"]) ∧
    (qualified457 r c → ¬ literal457 r) := by
  refine ⟨by decide, ?_⟩
  unfold qualified457 literal457
  omega

theorem consequence (r c : Nat) :
    ((words.drop 6).take 4 = ["אין", "מקבלין", "עליהם", "שכר"]) ∧
    (qualified457 r c → r ≠ c ∧ r ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold qualified457
  omega

end Talmud.TheProvisionalDenialOfReward
