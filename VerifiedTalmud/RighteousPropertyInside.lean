import VerifiedTalmud.Catalog
/-! 10:7:1. The flag says whether inside the city. Save them. -/
namespace Talmud.RighteousPropertyInside
open Catalog

def words : List String := ["משנה:", "הַכֵּה", "תַכֶּה", "אֶת", "יוֹשְׁבֵי", "הָעִיר", "הַהִוא", "לְפִי", "חָרֶב.", "הַחַמֶּרֶת", "וְהַגַּמֶּלֶת", "הָעוֹבֶרֶת", "מִמָּקוֹם", "לְמָקוֹם", "הֲרֵי", "אֵלּוּ", "מַצִּילִין", "אוֹתָן.", "הַחֲרֵם", "אוֹתָהּ", "וְאֶת", "כָּל", "אֲשֶׁר", "בָּהּ", "וְאֶת", "בְּהֶמְתָּהּ", "לְפִי", "חָרֶב.", "מִיכָּאן", "אָמְרוּ", "נִכְסֵי", "צַדִּיקִים", "שֶׁבְּתוֹכָהּ", "אוֹבְדִין", "וְשֶׁבְּחוּצָה", "לָהּ", "פְּלֵיטִין", "וְשֶׁל", "רְשָׁעִים", "בֵּין", "מִתּוֹכָהּ", "בֵּין", "מֵחוּצָה", "לָהּ", "אוֹבְדִין:"]

abbrev lost4564 (wickedOrInside : Bool) : Bool := wickedOrInside

theorem textualCase  :
    ((words.drop 30).take 7 = ["נִכְסֵי", "צַדִּיקִים", "שֶׁבְּתוֹכָהּ", "אוֹבְדִין", "וְשֶׁבְּחוּצָה", "לָהּ", "פְּלֵיטִין"]) ∧
    (lost4564 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 9 = ["הַחַמֶּרֶת", "וְהַגַּמֶּלֶת", "הָעוֹבֶרֶת", "מִמָּקוֹם", "לְמָקוֹם", "הֲרֵי", "אֵלּוּ", "מַצִּילִין", "אוֹתָן."]) ∧
    (lost4564 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RighteousPropertyInside
