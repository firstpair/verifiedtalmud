import VerifiedTalmud.Catalog
/-! 9:8:1. The flag says whether she has his son. Returns to father’s house. -/
namespace Talmud.PriestsDaughterReturns
open Catalog

def words : List String := ["משנה:", "בַּת", "כֹּהֵן", "שֶּׁנִּשֵּׂאת", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "מֵת", "וְלָהּ", "מִמֶּנּוּ", "בֵן", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "נִשֵּׂאת", "לַלֵּוִי", "תֹּאכַל", "בַּמַּעֲשֵׂר.", "מֵת", "וְלָהּ", "מִמֶּנּוּ", "בֵן", "תֹּאכַל", "בַּמַּעֲשֵׂר.", "נִשֵּׂאת", "לְכֹהֵן", "תֹּאכַל", "בַּתְּרוּמָה.", "מֵת", "וְלָהּ", "מִמֶּנּוּ", "בֵן", "תֹּאכַל", "בַּתְּרוּמָה.", "מֵת", "בְּנָהּ", "מִכֹּהֵן", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "מִלֵּוִי", "לֹא", "תֹאכַל", "בַּמַּעֲשֵׂר.", "מֵת", "בְּנָהּ", "מִיִּשְׂרָאֵל", "חוֹזֶרֶת", "לְבֵית", "אָבִיהָ", "וְעַל", "זוֹ", "נֶאֱמַר", "וְשָׁבָה", "אֶל", "בֵּית", "אָבִיהָ", "כִּנְעוּרֶיהָ."]

abbrev eatsTeruma4572 (sonFromIsraelite : Bool) : Bool := !sonFromIsraelite

theorem textualCase  :
    ((words.drop 1).take 7 = ["בַּת", "כֹּהֵן", "שֶּׁנִּשֵּׂאת", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה."]) ∧
    (eatsTeruma4572 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 6 = ["מֵת", "בְּנָהּ", "מִיִּשְׂרָאֵל", "חוֹזֶרֶת", "לְבֵית", "אָבִיהָ"]) ∧
    (eatsTeruma4572 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsDaughterReturns
