import VerifiedTalmud.Catalog
/-! 4:10:1. The flag says whether it was written. It is a court stipulation. -/
namespace Talmud.RansomEvenIfNotWritten
open Catalog

def words : List String := ["משנה:", "לֹא", "כָתַב", "לָהּ", "אִם", "תִּשְׁתַּבְּיָין", "אֶפְרְקִינִיךְ", "וְאוֹתְבִינִיךְ", "לִי", "לְאִינְתּוּ", "וּבַכֹּהֲנוֹת", "אֲהַדְרִינִךְ", "לִמְדִינְתִּיךְ", "חַיָיב", "שֶׁהוּא", "תְּנַאי", "בֵּית", "דִּין.", "נִשְׁבֵּית", "חַיָיב", "לִפְדּוֹתָהּ", "וְאִם", "אָמַר", "הֲרֵי", "גִּיטָּהּ", "וּכְתוּבָּתָהּ", "תִּפְדֶה", "אֶת", "עַצְמָהּ", "אֵינוֹ", "רַשַּׁאי.", "לָקְתָה", "חַיָיב", "לְרַפּוֹתָהּ.", "אָמַר", "הֲרֵי", "גִּיטָּהּ", "וּכְתוּבָּתָהּ", "תִּפְדֶה", "אֶת", "עַצְמָהּ", "רַשַּׁאי."]

abbrev obligated2812 (written : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["לֹא", "כָתַב", "לָהּ", "אִם", "תִּשְׁתַּבְּיָין", "אֶפְרְקִינִיךְ"]) ∧
    (obligated2812 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["חַיָיב", "שֶׁהוּא", "תְּנַאי", "בֵּית", "דִּין."]) ∧
    (obligated2812 false = obligated2812 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RansomEvenIfNotWritten
