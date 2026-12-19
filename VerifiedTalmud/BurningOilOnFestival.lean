import VerifiedTalmud.Catalog
/-! 2:2:2. The flag says whether teruma to burn. Lit. -/
namespace Talmud.BurningOilOnFestival
open Catalog

def words : List String := ["הלכה:", "אֵין", "מַדְלִיקִין", "בְּשֶׁמֶן", "שְׂרֵיפָה", "בְּיוֹם", "טוֹב", "כול׳.", "הָא", "בְכָל", "אִילֵּין", "קַדְמָאֵי", "מַדְלִיקִין."]

abbrev light4484 (burningOil : Bool) : Bool := !burningOil

theorem textualCase  :
    ((words.drop 1).take 6 = ["אֵין", "מַדְלִיקִין", "בְּשֶׁמֶן", "שְׂרֵיפָה", "בְּיוֹם", "טוֹב"]) ∧
    (light4484 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["הָא", "בְכָל", "אִילֵּין", "קַדְמָאֵי", "מַדְלִיקִין."]) ∧
    (light4484 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningOilOnFestival
