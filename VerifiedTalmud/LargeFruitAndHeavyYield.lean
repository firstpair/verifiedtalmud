import VerifiedTalmud.Catalog
/-! 1:3:2–3. The flags mark large fruit and a heavy yield. One opinion reckons by thirds and the other by ninths; the amounts themselves are not modeled. -/
namespace Talmud.LargeFruitAndHeavyYield
open Catalog

def paragraph2 : List String := ["הלכה:", "אֶחָד", "אִילַן", "סְרָק", "כו׳.", "וְלָמָּה", "אָמְרוּ", "תְאֵינִים", "עַל", "יְדֵי", "שֶׁפֵּירוֹתֵיהֶן", "גַּסִּין", "וְהֵן", "עוֹשׂוֹת", "הַרְבֶּה.", "הֲרֵי", "אֶתְרוֹג", "פֵּירוֹתָיו", "גַּסִּין", "וְאֵינוֹ", "עוֹשֶׂה", "הַרְבֶּה.", "הֲרֵי", "זֵיתִין", "עוֹשִׂין", "הַרְבֶּה", "וְאֵין", "פֵּירוֹתֵיהֶן", "גַּסִּין.", "וְאֵילּוּ", "עוֹשׂוֹת", "הַרְבֶּה", "וּפֵירוֹתֵיהֶן", "גַּסִּין.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "אָדָא", "כָּל", "אִילָנַיָּא", "עָבְדִין", "שָׁנָה", "פָּרָא", "שָׁנָה", "וְהָדָא", "תְאֵינְתָה", "עָבְדָה", "כָּל", "שָׁנָה."]
def paragraph3 : List String := ["הָיָה", "אֶחָד", "עוֹשֶׂה", "כו׳.", "רִבִּי", "בִּיבִי", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "וּבִלְבַד", "שֶׁלֹּא", "יִפְחוֹת", "מֵחֶשְׁבּוֹן", "מְשׁוּלָּשִׁים.", "זְעִירָא", "בַּר", "חִינְנָא", "אָמַר", "וּבִלְבַד", "שֶׁלֹּא", "יִפְחוֹת", "מֵחֶשְׁבּוֹן", "מְתוּשָׁעִים."]

def words : List String := paragraph2 ++ paragraph3
abbrev likeFig (largeFruit heavyYield : Bool) := largeFruit && heavyYield

theorem textualCase (l : Bool) :
    ((words.drop 15).take 7 = ["הֲרֵי", "אֶתְרוֹג", "פֵּירוֹתָיו", "גַּסִּין", "וְאֵינוֹ", "עוֹשֶׂה", "הַרְבֶּה."]) ∧
    (likeFig l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (thirds ninths : Nat) :
    ((words.drop 62).take 2 = ["מֵחֶשְׁבּוֹן", "מְשׁוּלָּשִׁים."] ∧
     (words.drop 71).take 2 = ["מֵחֶשְׁבּוֹן", "מְתוּשָׁעִים."]) ∧
    (thirds = 3 → ninths = 9 → thirds < ninths) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LargeFruitAndHeavyYield
