import VerifiedTalmud.Catalog
/-! 15:3:1–2. The flags mark remarriage and a claim on the estate. Their argument accepts her word for the first only. The question about the daughters’ maintenance is left open here. The model shows why it arises, since a claim on the estate was refused. -/
namespace Talmud.WidowTestimonyScope
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "תִּינָּשֵׂא", "וְתִיטּוֹל", "כְּתוּבָתָהּ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "תִּינָּשֵׂא", "וְלֹא", "תִיטּוֹל", "כְּתוּבָתָהּ.", "אָמְרוּ", "לָהֶן", "בֵּית", "שַׁמַּי", "הִיתַּרְתֶּם", "אֶת", "עֶרְוָה", "הַחֲמוּרָה", "וְלֹא", "תַתִּירוּ", "אֶת", "הַמָּמוֹן", "הַקַּל.", "אָמרוּ", "לָהֶן", "בֵּית", "הִלֵּל", "מָצִינוּ", "שֶׁאֵין", "הָאַחִין", "נַכְנָסִין", "לַנַּחֲלָה", "עַל", "פִּיהָ.", "אָמְרוּ", "לָהֶן", "בֵּית", "שַׁמַּי", "וַהֲלֹא", "מִסֵּפֶר", "כְּתוּבָתָהּ", "נִלְמוֹד", "שֶׁהוּא", "כוֹתֵב", "לָהּ", "שֶׁאִם", "תִּינָּשְׂאִי", "לְאַחֵר", "תִּיטְּלִי", "מַה", "שֶׁכָּתוּב", "לִיךְ.", "חָזְרוּ", "בֵית", "הִלֵּל", "לְהוֹרוֹת", "כְּבֵית", "שַׁמַּי."]
def paragraph2 : List String := ["הלכה:", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "תִּינָּשֵׂא", "כול׳.", "בָּנוֹת", "מַהוּ", "שֶּׁיִּיכָּנְסוּ", "לִמְזוֹנוֹת", "עַל", "פִּיהָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev relies (marriage inheritance : Bool) := marriage && !inheritance

theorem textualCase (m i : Bool) :
    ((words.drop 10).take 4 = ["תִּינָּשֵׂא", "וְלֹא", "תִיטּוֹל", "כְּתוּבָתָהּ."] ∧
     (words.drop 32).take 6 = ["שֶׁאֵין", "הָאַחִין", "נַכְנָסִין", "לַנַּחֲלָה", "עַל", "פִּיהָ."]) ∧
    (relies m i = true ↔ m = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 68).take 6 = ["בָּנוֹת", "מַהוּ", "שֶּׁיִּיכָּנְסוּ", "לִמְזוֹנוֹת", "עַל", "פִּיהָ."]) ∧
    (relies false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WidowTestimonyScope
