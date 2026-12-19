import VerifiedTalmud.Catalog
/-! 11:6:1–2, 11:6:4. With other prerequisites fixed, require inadvertence at both endpoints and completion of the intended throw. The discussion questions how to describe deliberateness after the action starts. Compare the stated Sabbath harvest and forbidden fat examples. Keep the actual full measure fixed. The incidental-action exemption distinguishes the two. -/
namespace Talmud.ShabbatEndpointsAndIncidentalActs
open Catalog

def paragraph1 : List String := ["משנה:", "הַזּוֹרֵק", "וְנִזְכַּר", "עַד", "שֶׁלֹּא", "תֵצֵא", "מִיָּדוֹ", "קְלָטָהּ", "אַחֵר", "קְלָטָהּ", "כֶּלֶב", "אוֹ", "שֶׁנִּשְׂרְפָה", "פָּטוּר.", "זָרַק", "לַעֲשׂוֹת", "חַבּוּרָה", "בֵּין", "בָּאָדָם", "בֵּין", "בַּבְּהֵמָה", "וְנִזְכַּר", "עַד", "שֶׁלֹּא", "נַעֲשֵׂית", "חַבּוּרָה", "פָּטוּר.", "זֶה", "הַכְּלָל", "כָּל", "חַיָיבֵי", "חַטָּאוֹת", "אֵינָן", "חַיָיבִין", "עַד", "שֶׁתְּהֵא", "תְחִלָּתָן", "וְסוֹפָן", "שְׁגָגָה.", "תְּחִילָּתָן", "שְׁגָגָה", "וְסוֹפָן", "זָדוֹן", "תְּחִלָּתָן", "זָדוֹן", "וְסוֹפָן", "שְׁגָגָה", "פְּטוּרִין", "עַד", "שֶׁתְּהֵא", "תְחִילָּתָן", "וְסוֹפָן", "שְׁגָגָה:"]
def paragraph2 : List String := ["הלכה:", "ו׳.", "כֵּינִי", "מַתְנִיתָא.", "וְהֵזִיד.", "וְקַשְׁיָא.", "אִילּוּ", "יָרָה", "חֵץ", "לַהֲרוֹג", "בּוֹ", "אֶת", "הַנֶּפֶשׁ", "וְהִתְרוּ", "בוֹ", "וְחָזַר", "בּוֹ.", "שֶׁמָּא", "כְלוּם", "הוּא.", "הֲוֵי", "סוֹפָךְ", "מֵימַר.", "וְהֵזִיד."]
def paragraph4 : List String := ["תַּנֵּי.", "אֵין", "מִתְעַסְּקִין", "לֹא", "בַחֲלָבִים", "וְלֹא", "בָעֲרָיוֹת.", "הַמִּתְעַסֵּק", "בַּשַּׁבָּת", "פָטוּר.", "בַּחֲלָבִים", "וּבָעֲרָיוֹת", "חַיָיב.", "הֵיךְ", "עֲבִידָא.", "אָמַר.", "הֲרֵי", "אֲנִי", "קוֹצֵר", "חֲצִי", "גְּרוֹגֶרֶת.", "וְקָצַר", "כִּגְרוֹגֶרֶת", "פָּטוּר.", "הֲרֵי", "אֲנִי", "אוֹכֵל", "חֲצִי", "זַיִת.", "וְאָכַל", "כְּזַיִת", "חַיָיב.", "הֲרֵי", "אֲנִי", "מִתְחַמֵּם", "בָּהּ.", "וְהֶעֱרָה", "בָהּ", "חַיָיב."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph4
def liability (start finish completed : Bool) := start && finish && completed
def measure (sabbath incidental full : Bool) := full && !(sabbath && incidental)

theorem bothEnds (start finish done : Bool) :
    ((words.drop 48).take 5 = ["עַד", "שֶׁתְּהֵא", "תְחִילָּתָן", "וְסוֹפָן", "שְׁגָגָה:"] ∧
     (words.drop 55).take 3 = ["כֵּינִי", "מַתְנִיתָא.", "וְהֵזִיד."]) ∧
    (liability start finish done = true ↔ start = true ∧ finish = true ∧ done = true) := by
  refine ⟨by decide, ?_⟩
  cases start <;> cases finish <;> cases done <;> decide

theorem twoExamples (incidental : Bool) :
    ((words.drop 93).take 5 = ["הֲרֵי", "אֲנִי", "קוֹצֵר", "חֲצִי", "גְּרוֹגֶרֶת."] ∧
     (words.drop 101).take 5 = ["הֲרֵי", "אֲנִי", "אוֹכֵל", "חֲצִי", "זַיִת."]) ∧
    (measure true incidental true ≠ measure false incidental true ↔ incidental = true) := by
  refine ⟨by decide, ?_⟩
  cases incidental <;> decide

end Talmud.ShabbatEndpointsAndIncidentalActs
