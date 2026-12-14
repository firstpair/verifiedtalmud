import VerifiedTalmud.Catalog
/-! 2:11:2. The flags record whether the judge’s own overhanging tree had been cut and whether the other party’s tree overhangs. The Roman neighbor says one who judges everyone but not himself is no man, so without cutting his own the judge orders nothing. The judge, Rebbi Jonathan, is not linked because the catalog entry for that name is the tanna. The same definition. Only after his own tree was cut overnight did he rule, and then the order follows the overhang. -/
namespace Talmud.OverhangingTreeOfTheJudge
open Catalog

def words : List String := ["הלכה:", "אִילָן", "שֶׁהוּא", "נוֹטֶה", "לְתוֹךְ", "שְׂדֵה", "חֲבֵירוֹ", "כול׳.", "אִילָן", "שֶׁהוּא", "נוֹטֶה", "לִרְשׁוּת", "הָרַבִּים", "כול׳.", "רִבִּי", "יוֹנָתָן", "הֲוָה", "דָאִין", "טַבָּאוּת", "וַהֲוָה", "תַמָּן", "חַד", "רוֹמַיי", "וַהֲוָה", "מְגֵירֵיהּ", "בְּחַקְלָא", "וּבְבֵיתָא.", "וַהֲוָה", "לְרִבִּי", "יוֹנָתָן", "חַד", "אִילָן", "נָטָה", "גַו", "דְּהַהוּא", "רוֹמַיָיה.", "אֲתַא", "קוֹמֵי", "חַד", "דַּיָין", "אָכֵן.", "אֲמַר", "לוֹן.", "אָזְלוֹן", "וָתוֹן", "בְּצַפְרָא.", "אֲמַר", "הַהוּא", "רוֹמַיָיה.", "בְּגִינִי", "לָא", "נְפַק", "דִּינָא.", "לְמָחָר", "אֲנָא", "מְבַטֵּל", "אילו", "מדידי", "וַחֲמִי", "הֵיאַךְ", "דִּינָא", "נְפַק.", "אִין", "הֲוָה", "דָאִין", "כָּל", "עַמָּא", "וְלָא", "דָאִין", "נַפְשֵׁיהּ", "לֵית", "הוּא", "בַּר", "נַשׁ.", "בְּאַפְתִּי", "רַמְשָׁא", "שְׁלַח", "רִבִּי", "יוֹנָתָן", "בָּתָר", "נַגָּרֵיהּ.", "אֲמַר.", "פּוּק", "קוֹץ", "מַה", "דְנָטָה", "גַו", "רוֹמַיָיה.", "בְּצַפְרָא", "קְרַץ", "בַּעַל", "דִּינֵיהּ", "לְגַבֵּיהּ.", "אֲמֵר", "לֵיהּ.", "זִיל", "קוֹץ", "מַה", "דְנָטָה", "גַו", "דִּידֵיהּ.", "אֲמַר", "לֵיהּ", "רוֹמַיָיה.", "דִּידָךְ", "מַה.", "אֲמַר", "לֵיהּ.", "פּוּק", "חֲמִי", "יָתֵיהּ", "כְּמַה", "דִידִי", "עֲבִד", "עֲבַד", "דִּידָךְ.", "נְפַק", "חֲמִיתֵיהּ.", "אֲמַר.", "בָּרוּךְ", "אֱלֹהֲהוֹן", "דִּיהוּדָאֵי."]

abbrev ordered (ownTreeCut neighborTreeOverhangs : Bool) := ownTreeCut && neighborTreeOverhangs

theorem textualCase (n : Bool) :
    ((words.drop 62).take 12 = ["אִין", "הֲוָה", "דָאִין", "כָּל", "עַמָּא", "וְלָא", "דָאִין", "נַפְשֵׁיהּ", "לֵית", "הוּא", "בַּר", "נַשׁ."]) ∧
    (ordered false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (j n : Bool) :
    ((words.drop 95).take 6 = ["זִיל", "קוֹץ", "מַה", "דְנָטָה", "גַו", "דִּידֵיהּ."]) ∧
    (ordered j n = true ↔ j = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases n <;> decide

end Talmud.OverhangingTreeOfTheJudge
