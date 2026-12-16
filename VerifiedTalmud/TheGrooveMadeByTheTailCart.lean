import VerifiedTalmud.Catalog
/-! 5:4:3. The restriction concerns the little carriage under the tails of rams. The concern is the groove made by the carriage. Absence of this particular reason alone would not establish permission. -/
namespace Talmud.TheGrooveMadeByTheTailCart
open Catalog

def words : List String := ["אֵין", "הַזְּכָרִים", "יוֹצְאִין", "בַּעֲגָלָה", "שֶׁתַּחַת", "הָאַלְיָה", "שֶׁלָּהֶן.", "מִפְּנֵי", "שֶׁהוּא", "עוֹשֶׂה", "חֶרֶץ."]

abbrev reason424 (cart groove : Bool) := cart && groove

theorem textualCase  :
    ((words.drop 0).take 7 = ["אֵין", "הַזְּכָרִים", "יוֹצְאִין", "בַּעֲגָלָה", "שֶׁתַּחַת", "הָאַלְיָה", "שֶׁלָּהֶן."]) ∧
    ((words.drop 3).take 4 = ["בַּעֲגָלָה","שֶׁתַּחַת","הָאַלְיָה","שֶׁלָּהֶן."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 7).take 4 = ["מִפְּנֵי", "שֶׁהוּא", "עוֹשֶׂה", "חֶרֶץ."]) ∧
    (reason424 true g = g ∧ reason424 false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheGrooveMadeByTheTailCart
