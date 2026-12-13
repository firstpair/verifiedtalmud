import VerifiedTalmud.Catalog
/-! 6:3:4. Combine the two ten-resident examples as separate accounts. The total shortfall is zero if and only if each account independently covers ten residents. Duplicate acts are not counted. If each of the twenty residents has at most one act credited, nineteen completed acts leave one house complete and the other short by exactly one. This counts residents whose rights are covered, leaving the question of agency separate. -/
namespace Talmud.AbbaAndTheTenResidents
open Catalog

def words : List String := ["רַב", "חַסְדַּאי", "אָמַר.", "עֲשָׂרָה", "יִשְׂרָאֵל", "שֶׁהָיוּ", "דָרִין", "בְּבַיִת", "אֶחָד.", "כָּל", "אֶחָד", "וְאֶחָד", "צָרִיךְ", "לְבַטֵּל", "רְשׁוּתוֹ.", "אָמַר", "רִבִּי", "יָסָא.", "עֲשָׂרָה", "גוֹיִם", "שֶׁהָיוּ", "דָרִין", "בְּבַיִת", "אֶחָד.", "כָּל", "אֶחָד", "וְאֶחָד", "צָרִיךְ", "לְהַשְׂכִּיר", "רְשׁוּתוֹ.", "אָמַר", "רִבִּי", "בָּא.", "מַעֲשֶׂה", "בְאִשְׁתּוֹ", "שֶׁלְפַּרְסִי", "אֶחָד", "שֶׁהִשְׂכִּירָה", "חָצֵר", "שֶׁלָּהּ", "שֶׁלֹּא", "מִדַּעַת", "בַּעֲלָהּ.", "אֲתַא", "קוֹמֵי", "רִבִּי", "שְׁמוּאֵל", "וְשָׁרָא.", "סָבְרִין", "מֵימַר.", "אֲפִילוּ", "שַׁמָּשׁוֹ", "וּלְקִיטוֹ.", "הֲלָכָה.", "יִשְׂרָאֵל", "מְבַטֵּל", "וְהַגּוֹי", "מַשְׂכִּיר.", "וִיבַטֵּל", "הוּא", "הַגּוֹי.", "חָזַר", "הוּא", "בוֹ.", "מֵעַתָּה", "אֲפִילוּ", "מַשְׂכִּיר", "חָזַר", "הוּא", "בוֹ.", "מִיכָּן", "וָהֵילַךְ", "בְּגֶזֶל", "הוּא", "מִשְׁתַּמֵּשׁ."]

def remainingRights (ceded leased : Nat) := (10-ceded)+(10-leased)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 31).take 2 = ["רִבִּי", "בָּא."]) else
  false

theorem textualCase (g l : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 6 = ["עֲשָׂרָה", "יִשְׂרָאֵל", "שֶׁהָיוּ", "דָרִין", "בְּבַיִת", "אֶחָד."] ∧
     (words.drop 9).take 6 = ["כָּל", "אֶחָד", "וְאֶחָד", "צָרִיךְ", "לְבַטֵּל", "רְשׁוּתוֹ."] ∧
     (words.drop 18).take 6 = ["עֲשָׂרָה", "גוֹיִם", "שֶׁהָיוּ", "דָרִין", "בְּבַיִת", "אֶחָד."] ∧
     (words.drop 24).take 6 = ["כָּל", "אֶחָד", "וְאֶחָד", "צָרִיךְ", "לְהַשְׂכִּיר", "רְשׁוּתוֹ."]) ∧
    (remainingRights g l = 0 ↔ 10 ≤ g ∧ 10 ≤ l) := by
  refine ⟨by decide, ?_⟩
  unfold remainingRights
  omega

theorem consequence (g l : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 54).take 4 = ["יִשְׂרָאֵל", "מְבַטֵּל", "וְהַגּוֹי", "מַשְׂכִּיר."] ∧
     (words.drop 24).take 6 = ["כָּל", "אֶחָד", "וְאֶחָד", "צָרִיךְ", "לְהַשְׂכִּיר", "רְשׁוּתוֹ."]) ∧
    (g ≤ 10 → l ≤ 10 → g+l = 19 → remainingRights g l = 1 ∧ ((g = 10 ∧ l = 9) ∨ (g = 9 ∧ l = 10))) := by
  refine ⟨by decide, ?_⟩
  unfold remainingRights
  omega

end Talmud.AbbaAndTheTenResidents
