import VerifiedTalmud.Catalog
/-! 6:1:1. The first coordinate tracks the requirement to loosen the threads or ribbons for immersion. The second concerns going out with the two specified ornaments. Compare the two stated conditions only. Removing one restriction does not settle other requirements. -/
namespace Talmud.LoosenedThreadsAndSewnOrnaments
open Catalog

def words : List String := ["משנה:", "בַּמָּה", "אִשָּׁה", "יוֹצְאָה", "וּבַמָּה", "אֵינָהּ", "יוֹצְאָה.", "לֹא", "תֵצֵא", "אִשָּׁה", "לֹא", "בְחוּטֵי", "צֶמֶר", "וְלֹא", "בְחוּטֵי", "פִשְׁתָּן", "וְלֹא", "בִרְצוּעוֹת", "שֶׁבְּרֹאשָׁהּ", "וְלֹא", "תִטְבּוֹל", "בָּהֶן", "עַד", "שֶׁתְּרַפֵּם.", "לֹא", "בַטּוֹטֶפֶת", "וְלֹא", "בַסַּנְבּוּטִין", "בִּזְמַן", "שֶׁאֵינָן", "תְּפוּרִין", "וְלֹא", "בַכָּבוּל", "לִרְשׁוּת", "הָרַבִּים.", "וְלֹא", "בְעִיר", "שֶׁל", "זָהָב", "וְלֹא", "בַקַּטֶלָה", "וְלֹא", "בַנְּזָמִים", "וְלֹא", "בְטַבַּעַת", "שֶׁאֵין", "עָלֶיהָ", "חוֹתָם", "וְלֹא", "בְמַחַט", "שֶׁאֵינָהּ", "נְקוּבָה", "וְאִם", "יָצָאת", "אֵינָהּ", "חַיֶיבֶת", "חַטָּאת:"]

abbrev restrictions1181 (loose sewn : Bool) := (!loose,!sewn)

theorem textualCase (l s : Bool) :
    ((words.drop 7).take 17 = ["לֹא", "תֵצֵא", "אִשָּׁה", "לֹא", "בְחוּטֵי", "צֶמֶר", "וְלֹא", "בְחוּטֵי", "פִשְׁתָּן", "וְלֹא", "בִרְצוּעוֹת", "שֶׁבְּרֹאשָׁהּ", "וְלֹא", "תִטְבּוֹל", "בָּהֶן", "עַד", "שֶׁתְּרַפֵּם."] ∧
     (words.drop 24).take 7 = ["לֹא", "בַטּוֹטֶפֶת", "וְלֹא", "בַסַּנְבּוּטִין", "בִּזְמַן", "שֶׁאֵינָן", "תְּפוּרִין"]) ∧
    ((restrictions1181 l s).1 = (restrictions1181 l (!s)).1 ∧ ((restrictions1181 l s).1 = false ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l s : Bool) :
    ((words.drop 24).take 7 = ["לֹא", "בַטּוֹטֶפֶת", "וְלֹא", "בַסַּנְבּוּטִין", "בִּזְמַן", "שֶׁאֵינָן", "תְּפוּרִין"]) ∧
    ((restrictions1181 l s).1 ≠ (restrictions1181 l s).2 ↔ l ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.LoosenedThreadsAndSewnOrnaments
