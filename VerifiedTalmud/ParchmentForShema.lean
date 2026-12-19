import VerifiedTalmud.Catalog
/-! 8:3:3. Small section. Two sections. -/
namespace Talmud.ParchmentForShema
open Catalog

def words : List String := ["קֶלַף", "כְּדֵי", "לִכְתּוֹב", "עָלָיו", "פָּרָשָׁה", "קְטַנָּה", "שֶׁבַּתְּפִלִּין", "שֶׁהִיא", "שְׁמַע", "יִשְׂרָאֵל.", "הָדָא", "דְאַתְּ", "אָמַר.", "בְּקוֹלֵף", "פְּנֵי", "הָעוֹר.", "בְּרַם", "בְּהֵין", "דּוּכְסוֹסְטוֹן.", "כְּדֵי", "לִכְתוֹב", "שְׁתֵּי", "פָרָשִׁיּוֹת", "שֶׁבִּמְזוּזָּה."]

abbrev mezuzaSections5193 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["קֶלַף", "כְּדֵי", "לִכְתּוֹב", "עָלָיו", "פָּרָשָׁה", "קְטַנָּה", "שֶׁבַּתְּפִלִּין"]) ∧
    (mezuzaSections5193 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["כְּדֵי", "לִכְתוֹב", "שְׁתֵּי", "פָרָשִׁיּוֹת", "שֶׁבִּמְזוּזָּה."]) ∧
    (mezuzaSections5193 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParchmentForShema
