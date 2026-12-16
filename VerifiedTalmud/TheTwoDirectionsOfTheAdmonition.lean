import VerifiedTalmud.Catalog
/-! 1:4:2. The parallel warning introduces an explicit negative before the second verb of retraction. The court also urges a woman certain of her innocence to stand by what she knows. -/
namespace Talmud.TheTwoDirectionsOfTheAdmonition
open Catalog

def words : List String := ["הלכה:", "הָיוּ", "מַעֲלִין", "אוֹתָהּ", "לְבֵית", "דִּין", "הַגָּדוֹל", "שֶׁבִּירוּשָׁלַםִ", "כול׳.", "כְּשֵׁם", "שֶׁמְּאַיְימִין", "עָלֶיהָ", "שֶׁתַּחֲזוֹר", "בָּהּ", "כָּךְ", "מְאַיְימִין", "עָלֶיהָ", "שֶׁלֹּא", "תַחֲזוֹר", "בָּהּ.", "וְאוֹמְרִין", "לָהּ.", "בִּתִּי.", "אִם", "טְהוֹרָה", "אַתְּ.", "דְּבָרִיא", "לָךְ", "שֶׁאַתְּ", "טְהוֹרָה.", "עִמְדִּי", "עַל", "בּוּרְיֵיךְ.", "שֶׁאֵין", "הַמַּיִם", "הָאֵילּוּ", "דוֹמִין", "אֶלָּא", "לְסַם", "יָבֵשׁ", "שֶׁהוּא", "נָתוּן", "עַל", "גַּבֵּי", "בָשָׂר", "חַי", "וְאֵינוֹ", "מַזִּיקוֹ.", "מָצָא", "שָׁם", "מַכָּה", "הִתְחִיל", "מְחַלְחֵל", "וְיוֹרֵד."]

abbrev counsel431 := (words.drop 30).take 3

theorem textualCase  :
    ((words.drop 9).take 11 = ["כְּשֵׁם", "שֶׁמְּאַיְימִין", "עָלֶיהָ", "שֶׁתַּחֲזוֹר", "בָּהּ", "כָּךְ", "מְאַיְימִין", "עָלֶיהָ", "שֶׁלֹּא", "תַחֲזוֹר", "בָּהּ."]) ∧
    (words[12]? = some "שֶׁתַּחֲזוֹר" ∧ (words.drop 17).take 2 = ["שֶׁלֹּא","תַחֲזוֹר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 7 = ["דְּבָרִיא", "לָךְ", "שֶׁאַתְּ", "טְהוֹרָה.", "עִמְדִּי", "עַל", "בּוּרְיֵיךְ."]) ∧
    (counsel431 = ["עִמְדִּי","עַל","בּוּרְיֵיךְ."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoDirectionsOfTheAdmonition
