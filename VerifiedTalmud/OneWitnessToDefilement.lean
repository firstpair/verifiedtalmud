import VerifiedTalmud.Catalog
/-! 6:2:1. She does not drink. Believed. -/
namespace Talmud.OneWitnessToDefilement
open Catalog

def words : List String := ["משנה:", "אָמַר", "עֵד", "אֶחָד", "אֲנִי", "רְאִיתִיהָ", "שֶׁנִּיטְמֵאת", "לֹא", "הָיְתָה", "שׁוֹתָה.", "וְלֹא", "עוֹד", "אֶלָּא", "אֲפִילוּ", "עֶבֶד", "אֲפִילוּ", "שִׁפְחָה", "הֲרֵי", "אֵלּוּ", "נֶאֱמָנִין", "אַף", "לְפָסְלָהּ", "מִכְּתוּבָּתָהּ.", "חֲמוֹתָהּ", "וּבַת", "חֲמוֹתָהּ", "וְצָרָתָהּ", "וִיבִמְתָּהּ", "וּבַת", "בַּעֲלָהּ", "הֲרֵי", "אֵלּוּ", "נֶאֱמָנוֹת.", "לֹא", "לְפָסְלָהּ", "מִכְּתוּבָּתָהּ", "אָמְרוּ", "אֶלָּא", "שֶׁלֹּא", "תִשְׁתֶּה."]

abbrev drinks4261 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 9 = ["אָמַר", "עֵד", "אֶחָד", "אֲנִי", "רְאִיתִיהָ", "שֶׁנִּיטְמֵאת", "לֹא", "הָיְתָה", "שׁוֹתָה."]) ∧
    (drinks4261 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["אֲפִילוּ", "עֶבֶד", "אֲפִילוּ", "שִׁפְחָה", "הֲרֵי", "אֵלּוּ", "נֶאֱמָנִין"]) ∧
    (drinks4261 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessToDefilement
