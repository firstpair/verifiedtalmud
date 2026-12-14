import VerifiedTalmud.Catalog
/-! 2:11:2. They drink at night but not by day, so that they can join the watch if the service grows heavy. The first flag marks the clan on duty, the second the night. The clan on duty is constantly at the service and may drink neither by day nor by night. -/
namespace Talmud.StandingMenDrinkAtNight
open Catalog

def words : List String := ["הלכה:", "מִפְּנֵי", "מָה", "אַנְשֵׁי", "מַעֲמָד", "מוּתָּרִין", "לִשְׁתּוֹת", "מַיִם", "בַּלֵּילוֹת", "אֲבָל", "לֹא", "בַיָּמִים.", "שֶׁאִם", "תִּכְבַּד", "הָעֲבוֹדָה", "עַל", "אַנְשֵׁי", "מִשְׁמָר", "יצְטָרְפוּ", "אַנְשֵׁי", "מַעֲמָד", "עִמָּהֶן.", "אַנְשֵׁי", "בֵית", "אָב", "לֹא", "בַיּוֹם", "וְלֹא", "בַלַּיְלָה.", "שֶׁהֵם", "תְּדִירִין", "בָּעֲבוֹדָה."]

abbrev mayDrinkWater (clanOnDuty atNight : Bool) := !clanOnDuty && atNight

theorem textualCase (n : Bool) :
    ((words.drop 1).take 8 = ["מִפְּנֵי", "מָה", "אַנְשֵׁי", "מַעֲמָד", "מוּתָּרִין", "לִשְׁתּוֹת", "מַיִם", "בַּלֵּילוֹת"]) ∧
    (mayDrinkWater false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 22).take 7 = ["אַנְשֵׁי", "בֵית", "אָב", "לֹא", "בַיּוֹם", "וְלֹא", "בַלַּיְלָה."]) ∧
    (mayDrinkWater true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.StandingMenDrinkAtNight
