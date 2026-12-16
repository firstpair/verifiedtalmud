import VerifiedTalmud.Catalog
/-! 1:1:1. The left branch records a spring, with true for new flow and false for established flow. The right branch distinguishes rainwater from pumped water. Neither method is allowed for this watering. -/
namespace Talmud.WaterSourcesForIrrigatedPlots
open Catalog

def words : List String := ["משנה:", "מַשְׁקִין", "בֵּית", "הַשְּׁלָחִין", "בַּמּוֹעֵד", "וּבַשְּׁבִיעִית", "בֵּין", "מִמַּעְיָין", "שֶׁיּוֹצֵא", "בַּתְּחִילָּה", "בֵּין", "מִמַּעְיָין", "שֶׁאֵין", "יוֹצֵא", "בַּתְּחִילָּה.", "אֲבָל", "לֹא", "מִמֵּי", "גְשָׁמִים", "וְלֹא", "מִמֵּי", "קֵילוֹן.", "וְאֵין", "עוֹשִׂין", "עוּגִיּוֹת", "לַגְּפָנִים:"]

abbrev source397 (source : Sum Bool Bool) := match source with | .inl _ => true | .inr _ => false

theorem textualCase (newFlow : Bool) :
    ((words.drop 6).take 9 = ["בֵּין", "מִמַּעְיָין", "שֶׁיּוֹצֵא", "בַּתְּחִילָּה", "בֵּין", "מִמַּעְיָין", "שֶׁאֵין", "יוֹצֵא", "בַּתְּחִילָּה."]) ∧
    (source397 (.inl newFlow) = true) := by
  refine ⟨by decide, ?_⟩
  cases newFlow <;> decide

theorem consequence (r : Bool) :
    ((words.drop 15).take 7 = ["אֲבָל", "לֹא", "מִמֵּי", "גְשָׁמִים", "וְלֹא", "מִמֵּי", "קֵילוֹן."]) ∧
    (source397 (.inr r) = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WaterSourcesForIrrigatedPlots
