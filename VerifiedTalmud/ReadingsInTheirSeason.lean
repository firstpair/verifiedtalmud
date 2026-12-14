import VerifiedTalmud.Catalog
/-! 3:7:1. Let r be the number of readers who share the passage. Breaks occur only between consecutive readers. Count Monday, Thursday and the Sabbath afternoon within a week of seven days. -/
namespace Talmud.ReadingsInTheirSeason
open Catalog

def words : List String := ["משנה:", "בַּחֲנוּכּה", "בַּנְּשִׂיאִים.", "בַּפּוּרִים", "וַיָּבֹא", "עֲמָלֵק.", "בְּרָאשֵׁי", "חֳדָשִׁים", "וּבְרָאשֵׁי", "חָדְשֵׁיכֶם.", "בַּמַּעֲמָדוֹת", "בְּמַעֲשֵׂה", "בְּרֵאשִׁית.", "בַּתַּעֲנִיּוֹת", "בְּרָכוֹת", "וּקְלָלוֹת.", "אֵין", "מַפְסִיקִין", "בַּקְּלָלוֹת", "אֶלָּא", "אֶחָד", "קוֹרֵא", "אֶת", "כּוּלָּן.", "בַּשֵּׁנִי", "וּבַחֲמִישִׁי", "וּבַשַׁבָּת", "בַּמִּנְחָה", "קוֹרִין", "כְּסִדְרָן", "וְאֵינוֹ", "עוֹלְה", "לָהֶן", "מִן", "הַחֶשְׁבּוֹן", "שֶׁנֶּאֱמַר", "וַיְדַבֵּר", "מֹשֶׁה", "אֶת", "מֹעֲדֵי", "ה׳", "אֶל", "בְּנֵי", "יִשְׂרָאֵל", "מִצְוָתָן", "שֶׁיְּהוּ", "קוֹרִין", "כָּל", "אֶחָד", "וְאֶחָד", "בִּזְמַנּוֹ:"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 37).take 1 = ["מֹשֶׁה"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 16).take 8 = ["אֵין", "מַפְסִיקִין", "בַּקְּלָלוֹת", "אֶלָּא", "אֶחָד", "קוֹרֵא", "אֶת", "כּוּלָּן."]) ∧
    (r = 1 → r - 1 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 24).take 6 = ["בַּשֵּׁנִי", "וּבַחֲמִישִׁי", "וּבַשַׁבָּת", "בַּמִּנְחָה", "קוֹרִין", "כְּסִדְרָן"]) ∧
    (n = 3 → n < 7 ∧ 7 - n = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReadingsInTheirSeason
