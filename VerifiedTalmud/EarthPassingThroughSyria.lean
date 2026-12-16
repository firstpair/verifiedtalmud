import VerifiedTalmud.Catalog
/-! 2:1:9. For this stated itinerary the first move gives imported earth Syrian status. The second leg of this itinerary imposes liability. The intermediate classification alone does not describe the final result. -/
namespace Talmud.EarthPassingThroughSyria
open Catalog

def words : List String := ["עָפָר", "חוּץ", "לָאָרֶץ", "שֶׁבָּא", "לְסוּרִיָּא", "נַעֲשֶׂה", "כְסוּרִיָּא.", "יָצָא", "מִשָּׁם", "לְכָאן", "נִתְחַיֵיב."]

abbrev arrival365 (here : Bool) (prior : String) := if here && prior == "Syrian status" then "obligated" else if !here && prior == "outside" then "Syrian status" else prior

theorem textualCase  :
    ((words.drop 0).take 7 = ["עָפָר", "חוּץ", "לָאָרֶץ", "שֶׁבָּא", "לְסוּרִיָּא", "נַעֲשֶׂה", "כְסוּרִיָּא."]) ∧
    (arrival365 false "outside" = "Syrian status") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["יָצָא", "מִשָּׁם", "לְכָאן", "נִתְחַיֵיב."]) ∧
    (arrival365 true (arrival365 false "outside") = "obligated" ∧ arrival365 true "Syrian status" ≠ arrival365 false "outside") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarthPassingThroughSyria
