import VerifiedTalmud.Catalog
/-! 8:1:14. Model a single transition to clarity in the described sauce. Only the criterion in this passage is represented. The first clear moment belongs to the prohibited side of the boundary. -/
namespace Talmud.ClarityAsTheBoundaryForMuries
open Catalog

def words : List String := ["הָדֵין", "צִירָא", "מוּרִיֵיסָא", "עַד", "שֶׁלֹּא", "יַצְלִיל", "שָׁרֵי.", "מִדְּהוּא", "צָלִיל", "אָסוּר."]

abbrev allowed443 (clearAt time : Nat) := time < clearAt

theorem textualCase (s t c : Nat) :
    ((words.drop 3).take 4 = ["עַד", "שֶׁלֹּא", "יַצְלִיל", "שָׁרֵי."]) ∧
    (s ≤ t → allowed443 c t → allowed443 c s) := by
  refine ⟨by decide, ?_⟩
  unfold allowed443
  omega

theorem consequence (c t : Nat) :
    ((words.drop 7).take 3 = ["מִדְּהוּא", "צָלִיל", "אָסוּר."]) ∧
    (allowed443 c t ∧ ¬ allowed443 c (t+1) ↔ c = t+1) := by
  refine ⟨by decide, ?_⟩
  unfold allowed443
  omega

end Talmud.ClarityAsTheBoundaryForMuries
