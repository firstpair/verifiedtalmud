import VerifiedTalmud.Catalog
/-! 7:5:2. For an unmarried priest’s daughter otherwise entitled to eat, the assault itself supplies no disqualification in this reading. Track the two independent qualifications in paragraph 1. Hold the man’s eligibility fixed. This tests the scope of the dietary rule in the passage and says nothing about culpability of the victim. -/
namespace Talmud.TheLimitedInferenceForAnUnmarriedWoman
open Catalog

def words : List String := ["הלכה:", "הָאוֹנֵס", "וְהַמְפַתֶּה", "כול׳.", "הָדָא", "אָמְרָה", "שֶׁאֵין", "אוֹנְסִין", "פּוֹסְלִין", "בִּכְהוּנָּה", "בִפְנוּיָה."]

abbrev mayEat1848 (ineligible pregnant : Bool) := !ineligible && !pregnant

theorem textualCase (i p : Bool) :
    ((words.drop 4).take 7 = ["הָדָא", "אָמְרָה", "שֶׁאֵין", "אוֹנְסִין", "פּוֹסְלִין", "בִּכְהוּנָּה", "בִפְנוּיָה."]) ∧
    (mayEat1848 i p = false ↔ i = true ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem consequence (i : Bool) :
    ((words.drop 6).take 5 = ["שֶׁאֵין", "אוֹנְסִין", "פּוֹסְלִין", "בִּכְהוּנָּה", "בִפְנוּיָה."]) ∧
    (mayEat1848 i false ≠ mayEat1848 i true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheLimitedInferenceForAnUnmarriedWoman
