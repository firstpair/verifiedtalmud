import VerifiedTalmud.Catalog
/-! 126b:9. Model the ruling for each comparison class as a Boolean. This version leaves the speakers unnamed. The vessel analogy inherits the vessel result. Leave the substantive rulings as parameters. -/
namespace Talmud.CompetingAnalogiesForAnOvenCover
open Catalog

def words : List String := ["לישנא", "אחרינא", "כי", "פליגי", "בכיסוי", "תנור", "מר", "מדמי", "ליה", "לכיסוי", "קרקע", "ומר", "מדמי", "ליה", "לכיסוי", "כלים:"]

abbrev oven (groundAnalogy ground vessel : Bool) := if groundAnalogy then ground else vessel

theorem textualCase (g v : Bool) :
    ((words.drop 6).take 5 = ["מר", "מדמי", "ליה", "לכיסוי", "קרקע"]) ∧
    (oven true g v = oven true g (!v)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases v <;> decide

theorem consequence (g v : Bool) :
    ((words.drop 11).take 5 = ["ומר", "מדמי", "ליה", "לכיסוי", "כלים:"]) ∧
    (oven true g v ≠ oven false g v ↔ g ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases v <;> decide

end Talmud.CompetingAnalogiesForAnOvenCover
