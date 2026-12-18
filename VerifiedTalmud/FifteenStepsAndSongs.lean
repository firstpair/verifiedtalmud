import VerifiedTalmud.Catalog
/-! 5:4:1. Number both lists from one. Reversal is one possible correspondence. The Mishnah specifies the number without assigning a song to each position. Under the same illustrative numbering only the central step keeps its number. -/
namespace Talmud.FifteenStepsAndSongs
open Catalog

def words : List String := ["משנה:", "הַחֲסִידִים", "וְאַנְשֵׁי", "מַעֲשֶׂה", "הָיוּ", "מְרַקְּדִין", "לִפְנֵיהֶן", "בַּאֲבוּקוֹת", "וְאוֹמֵר", "לִפְנֵיהֶן", "דִּבְרֵי", "תושְׁבָּחוֹת.", "וְהַלְוִיִּם", "בְּכִינּוֹרוֹת", "בִּנְבָלִים", "וּבִמְצִלְתַּיִם", "וּבְכָל", "כְּלֵי", "שִׁיר", "בְּלֹא", "מִסְפָּר", "עַל", "חֲמֵשׁ", "עֶשְׂרֵה", "מַעֲלוֹת", "הַיּוֹרְדוֹת", "מֵעֶזְרַת", "יִשְׂרָאֵל", "לְעֶזְרַת", "נָשִׁים", "כְּנֶגֶד", "חֲמֵשּׁ", "עֶשְׂרֶה", "שִׁיר", "הַמַּעֲלוֹת", "שֶׁבַּתְּהִילִּים", "שֶׁעֲלֵיהֶם", "עוֹמְדִים", "הַלְּוִים", "בְּשִׁיר."]

abbrev song1824 (step : Nat) := 16 - step

theorem textualCase (k : Nat) :
    ((words.drop 22).take 14 = ["חֲמֵשׁ", "עֶשְׂרֵה", "מַעֲלוֹת", "הַיּוֹרְדוֹת", "מֵעֶזְרַת", "יִשְׂרָאֵל", "לְעֶזְרַת", "נָשִׁים", "כְּנֶגֶד", "חֲמֵשּׁ", "עֶשְׂרֶה", "שִׁיר", "הַמַּעֲלוֹת", "שֶׁבַּתְּהִילִּים"]) ∧
    (1 ≤ k → k ≤ 15 → 1 ≤ song1824 k ∧ song1824 k ≤ 15 ∧ song1824 (song1824 k) = k) := by
  refine ⟨by decide, ?_⟩
  unfold song1824
  omega

theorem consequence (k : Nat) :
    ((words.drop 30).take 6 = ["כְּנֶגֶד", "חֲמֵשּׁ", "עֶשְׂרֶה", "שִׁיר", "הַמַּעֲלוֹת", "שֶׁבַּתְּהִילִּים"]) ∧
    (song1824 k = k ↔ k = 8) := by
  refine ⟨by decide, ?_⟩
  unfold song1824
  omega

end Talmud.FifteenStepsAndSongs
