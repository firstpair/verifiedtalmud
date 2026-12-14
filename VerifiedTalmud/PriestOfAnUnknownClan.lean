import VerifiedTalmud.Catalog
/-! 2:11:4. The flags record that he knows the men of his watch and the men of his clan. Knowing both, he is forbidden that day; knowing only his watch, the whole week. Rebbi says he is forbidden permanently, but this works to his advantage in that he may deliver eulogies. Rebbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.PriestOfAnUnknownClan
open Catalog

def words : List String := ["תַּנֵּי.", "כָּל", "מִי", "שֶׁהוּא", "מַכִּיר", "אַנְשֵׁי", "מִשְׁמָר", "שֶׁלּוֹ", "וְאַנְשֵׁי", "בֵית", "אַב", "שֶׁלּוֹ", "וְאֵינוֹ", "מִבָּתֵּי", "אָבוֹת", "קְבוּעִין", "אָסוּר", "כָּל", "אוֹתוֹ", "הַיּוֹם.", "וְכָל", "מִי", "שֶׁהוּא", "מַכִּיר", "אַנְשֵׁי", "מִשְׁמָר", "שֶׁלּוֹ", "וְאֵינוֹ", "מַכִּיר", "אַנְשֵׁי", "בֵית", "אַב", "שֶׁלּוֹ", "וְאֵינוֹ", "מִבָּתֵּי", "אָבוֹת", "קְבוּעִים", "אָסוּר", "כָּל", "אוֹתָהּ", "הַשַּׁבָּת.", "וְכָל", "מִי", "שֶׁאֵינוֹ", "מַכִּיר", "לֹא", "אַנְשֵׁי", "מִשְׁמָר", "שֶׁלּוֹ", "וְלֹא", "אַנְשֵׁי", "בֵית", "אַב", "שֶׁלּוֹ", "וְאֵינוֹ", "מִבָּתֵּי", "אָבוֹת", "קְבוּעִים.", "רִבִּי", "אוֹמֵר.", "אוֹמֵר", "אֲנִי", "שֶׁהוּא", "אָסוּר", "לְעוֹלָם.", "אֶלָּא", "שֶׁתַּקָּנָתוֹ", "קַלְקָלָתוֹ.", "שֶׁהוּא", "מוּתָּר", "בְּהֶסְפֵּד.", "כְּמַה", "דְתֵימַר.", "קַלְקָלָתוֹ", "תַּיקָּנָתוֹ", "שֶׁהוּא", "אָסוּר", "בְּהֶסְפֵּד.", "וְדִכְוָותָהּ.", "(תַּקָּנָתוֹ", "קַלְקָלָתוֹ)", "[קַלְקָלָתוֹ", "תַקָּנָתוֹ]", "שְׁיְּהֵא", "אָסוּר", "בִּמְלָאכָה."]

def forbiddenFor (knowsWatch knowsClan : Bool) : String := if knowsClan then "day" else if knowsWatch then "week" else "always"

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 58).take 1 = ["רִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 6 = ["וְאַנְשֵׁי", "בֵית", "אַב", "שֶׁלּוֹ", "וְאֵינוֹ", "מִבָּתֵּי"]) ∧
    (forbiddenFor true true = "day" ∧ forbiddenFor true false = "week") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 60).take 4 = ["אוֹמֵר", "אֲנִי", "שֶׁהוּא", "אָסוּר"]) ∧
    (forbiddenFor false false = "always") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestOfAnUnknownClan
