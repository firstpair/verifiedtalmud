import VerifiedTalmud.Catalog
/-! 1:4:2. Count the Cuthean signatures among the two witnesses. The Mishnah allows at most one. The flags say there is one Cuthean witness and that the Israelite signed last. -/
namespace Talmud.CutheanWitnessOnGet
open Catalog

def words : List String := ["הלכה:", "כָּל", "גֵּט", "שֶׁיֵּשׁ", "עָלָיו", "עֵד", "כּוּתִי", "פָּסוּל", "כול׳.", "עַל", "הַמָּמוֹן", "נֶחְשְׁדוּ", "וְעַל", "הַמָּמוֹן", "נִפְסְלוּ.", "לֹא", "נֶחְשְׁדוּ", "עַל", "הָעֲרָיוֹת.", "וְעֵידֵי", "נְפָשׁוֹת", "כְּעֵידֵי", "עֲרָיוֹת.", "מֵעַתָּה", "אֲפִילוּ", "שְׁנֵיהֶן", "כּוּתִים.", "שַׁנְיָיא", "הִיא", "שֶׁאֵינָן", "בְּקִיאִין", "בְּדִיקְדּוּקֵי", "גִּיטִּין.", "מֵעַתָּה", "אֲפִילוּ", "כוּתִי", "אֶחָד", "יִהְיֶה", "פָסוּל.", "אָמַר", "רִבִּי", "אָבִין.", "תִּיפְתָּר", "שֶׁחָתַם", "יִשְׂרָאֵל", "בַּסּוֹף.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אַתְיָיא", "כְּמָאן", "דְּאָמַר.", "עֵדִים", "חוֹתְמִין", "זֶה", "שֶׁלֹּא", "כְנֶגֶד", "זֶה.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "אֵין", "עֵדִים", "חוֹתְמִין", "אֶלָּא", "זֶה", "בִפְנֵי", "זֶה.", "אֲפִילוּ", "חָתַם", "כּוּתִי", "בַּסּוֹף", "כָּשֵׁר."]

abbrev valid (cutheans : Nat) := decide (cutheans ≤ 1)

theorem textualCase  :
    ((words.drop 23).take 4 = ["מֵעַתָּה", "אֲפִילוּ", "שְׁנֵיהֶן", "כּוּתִים."]) ∧
    (valid 2 = false ∧ valid 1 = true ∧ valid 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (one israeliteLast : Bool) :
    ((words.drop 42).take 4 = ["תִּיפְתָּר", "שֶׁחָתַם", "יִשְׂרָאֵל", "בַּסּוֹף."]) ∧
    ((one && israeliteLast) = true ↔ one = true ∧ israeliteLast = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases israeliteLast <;> decide

end Talmud.CutheanWitnessOnGet
