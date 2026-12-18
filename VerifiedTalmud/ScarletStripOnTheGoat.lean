import VerifiedTalmud.Catalog
/-! 4:2:1. The flag says whether it is the sent goat. By its place of slaughter. -/
namespace Talmud.ScarletStripOnTheGoat
open Catalog

def words : List String := ["משנה:", "קָשַׁר", "לָשׁוֹן", "שֶׁל", "זְהוֹרִית", "בְּרֹאשׁ", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "הֶעֱמִידוֹ", "כְּנֶגֶד", "בֵּית", "שִׁילוּחוֹ.", "וְלַנִּשְׁחָט", "כְּנֶגֶד", "בֵּית", "שְׁחִיטָתוֹ.", "בָּא", "לוֹ", "אֵצֶל", "פָּרוֹ", "שְׁנִיָּיה", "וְסָמַךְ", "שְׁתֵּי", "יָדָיו", "עָלָיו", "וְנִתְוַדֶּה.", "וְכָךְ", "הָיָה", "אוֹמֵר", "אָנָּא", "הַשֵּׁם", "עָוִיתִי", "פָּשַׁעְתִּי", "חָטָאתִי", "לְפָנֶיךָ", "אֲנִי", "וּבֵיתִי", "וּבְנֵי", "אַהֲרֹן", "עַם", "קְדוֹשֶׁיךָ.", "אָנָּא", "הַשֵּׁם", "כַּפֶּר", "נָא", "לָעֲוֹונוֹת", "וגו׳."]

abbrev placed2830 (sent : Bool) : String := if sent then "departure gate" else "slaughter place"

theorem textualCase  :
    ((words.drop 1).take 11 = ["קָשַׁר", "לָשׁוֹן", "שֶׁל", "זְהוֹרִית", "בְּרֹאשׁ", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "הֶעֱמִידוֹ", "כְּנֶגֶד", "בֵּית", "שִׁילוּחוֹ."]) ∧
    (placed2830 true = "departure gate") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["וְלַנִּשְׁחָט", "כְּנֶגֶד", "בֵּית", "שְׁחִיטָתוֹ."]) ∧
    (placed2830 false = "slaughter place") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScarletStripOnTheGoat
