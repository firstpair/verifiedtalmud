import VerifiedTalmud.Catalog
/-! 2:2:1. By king, prophet, Urim and Tummim. The Sanhedrin, two thanksgiving offerings and song. -/
namespace Talmud.AddingToTheCourtyard
open Catalog

def words : List String := ["משנה:", "אֶחָד", "נִכְנַס", "לָעֲזָרָה", "וְאֶחָד", "נִכְנַס", "לְתוֹסֶפֶת", "הָעֲזָרָה", "שֶׁאֵין", "מוֹסִיפִין", "עַל", "הָעִיר", "וְעַל", "הָעֲזָרוֹת", "אֶלָּא", "כַמֶּלֶךְ", "וְנָבִיא", "וְאוּרִים", "וְתוּמִּים", "וּכְסַנְהֶדְרִין", "שֶׁל", "שִׁבְעִים", "וְאֶחָד", "וּכִשְׁתֵּי", "תוֹדוֹת", "וּבְשִׁיר", "וּבֵית", "דִּין", "מְהַלְּכִין", "וּשְׁתֵּי", "תוֹדוֹת", "אַחֲרֵיהֶן", "הַפְּנִימִית", "נֶאֱכֶלֶת", "וְהַחִיצוֹנָה", "נִשְׂרֶפֶת.", "וְכֹל", "שֶׁלֹּא", "נַעֲשָׂה", "בְכָל", "אֵילּוּ", "הַנִּכְנָס", "לְשָׁם", "אֵין", "חַיָּיבִין", "עָלֶיהָ:"]

abbrev requirements2713 : List String := ["king","prophet","Urim and Tummim","Sanhedrin of 71","two thanksgiving offerings","song"]

theorem textualCase  :
    ((words.drop 8).take 11 = ["שֶׁאֵין", "מוֹסִיפִין", "עַל", "הָעִיר", "וְעַל", "הָעֲזָרוֹת", "אֶלָּא", "כַמֶּלֶךְ", "וְנָבִיא", "וְאוּרִים", "וְתוּמִּים"]) ∧
    (requirements2713.take 3 = ["king","prophet","Urim and Tummim"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["וּכְסַנְהֶדְרִין", "שֶׁל", "שִׁבְעִים", "וְאֶחָד", "וּכִשְׁתֵּי", "תוֹדוֹת", "וּבְשִׁיר"]) ∧
    (requirements2713.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddingToTheCourtyard
