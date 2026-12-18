import VerifiedTalmud.Catalog
/-! 3:7:1. The flag says whether the offerer is a male priest. The daughter’s is eaten. -/
namespace Talmud.PriestAndPriestsDaughter
open Catalog

def words : List String := ["משנה:", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּישֵּׂאת", "לְכֹהֵן", "מִנְחָתָהּ", "נִשְׂרֶפֶת", "וְכֹהֶנֶת", "שֶׁנִּישֵּׂאת", "לְיִשְׂרָאֵל", "מִנְחָתָהּ", "נֶאֱכֶלֶת.", "מַה", "בֵין", "כֹּהֵן", "לְכֹהֶנֶת.", "מִנְחַת", "כֹּהֶנֶת", "נֶאֱכֶלֶת", "מִנְחַת", "כֹּהֵן", "אֵינָהּ", "נֶאֱכֶלֶת.", "כֹהֶנֶת", "מִתְחַלֶּלֶת", "וְאֵין", "כֹּהֵן", "מִתְחַלֵּל.", "כֹּהֶנֶת", "מִטַּמְּאָה", "לַמֵּתִים", "וְאֵין", "כֹּהֵן", "מִטַּמֵּא", "לַמֵּתִים.", "כֹּהֵן", "אוֹכֵל", "בְּקָדְשֵׁי", "קָדָשִׁים", "וְאֵין", "כֹּהֶנֶת", "אוֹכֶלֶת", "בְּקָדְשֵׁי", "קָדָשִׁים."]

abbrev eaten3052 (priest : Bool) : Bool := !priest

theorem textualCase  :
    ((words.drop 12).take 4 = ["מַה", "בֵין", "כֹּהֵן", "לְכֹהֶנֶת."]) ∧
    (eaten3052 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["מִנְחַת", "כֹּהֶנֶת", "נֶאֱכֶלֶת", "מִנְחַת", "כֹּהֵן", "אֵינָהּ", "נֶאֱכֶלֶת."]) ∧
    (eaten3052 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestAndPriestsDaughter
