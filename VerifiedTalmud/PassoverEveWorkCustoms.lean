import VerifiedTalmud.Catalog
/-! 4:1:1–2. The first flag says the place he left works before noon, the second that the place he came to does. He bears the restrictions of both, so he works only if both places work. The Halakhah grounds the ban on work by the rule that one should not be busy with one’s own work while one’s sacrifice is offered, citing the baraita that a person who vowed wood is forbidden three things on that day: funeral orations, fasting and work. -/
namespace Talmud.PassoverEveWorkCustoms
open Catalog

def paragraph1 : List String := ["משנה:", "מְקוֹם", "שֶׁנָּהֲגוּ", "לַעֲשׂוֹת", "מְלָאכָה", "בְּעַרְבֵי", "פְסָחִים", "עַד", "חֲצוֹת", "עוֹשִׂין.", "מְקוֹם", "שֶׁנָּהֲגוּ", "שֶׁלֹּא", "לַעֲשׂוֹת", "אֵין", "עוֹשִׂין.", "הַהוֹלֵךְ", "מִמְּקוֹם", "שֶׁעוֹשִׂין", "לִמְקוֹם", "שֶׁאֵינָן", "עוֹשִׂין", "אוֹ", "מִמְּקוֹם", "שֶׁאֵינָן", "עוֹשִׂין", "לִמְקוֹם", "שֶׁעוֹשִׂין", "נוֹתְנִין", "עָלָיו", "חוּמְרֵי", "הַמָּקוֹם", "שֶׁיָּצָא", "מִשָּׁם", "וְחוּמְרֵי", "הַמָּקוֹם", "שֶׁהָלַךְ", "לְשָׁם.", "וְאַל", "יְשַׁנֶּה", "אָדָם", "מִפְּנֵי", "הַמַּחֲלוֹקֶת:"]
def paragraph2 : List String := ["הלכה:", "מְקוֹם", "שֶׁנָּהֲגוּ", "לַעֲשׂוֹת", "מְלָאכָה", "כול׳.", "כְּתִיב", "שָׁם", "תִּזְבַּח", "אֶת", "הַפֶּסַח", "בָּעָרֶב.", "אֵין", "לִי", "אֶלָּא", "הוּא.", "שְׁלוּחוֹ", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "וּבִשַּׁלְתָּ", "וְאָכַלְתָּ.", "מַה", "תַלְמוּד", "לוֹמַר", "שָׁם", "תִּזְבַּח", "אֶת", "הַפֶּסַח", "בָּעָרֶב.", "אֵינוֹ", "בְדִין", "שֶׁתְּהֵא", "עָסוּק", "בִּמְלַאכְתָּךָ", "וְקָרְבָּנְךָ", "קָרֵב.", "אֲבָל", "אָסְרוּ", "מִלַּעֲשׂוֹת", "מְלָאכָה.", "כְּהָדָא", "דְתַנֵּי.", "לָהֵן", "כָּל", "אִינַשׁ", "דִּיהֲוֵי", "עֲלוֹהִי", "אָעִין", "וּבִיכּוּרִין.", "הָאוֹמֵר.", "הֲרֵי", "עָלַי", "עֵצִים", "לַמִּזְבֵּחַ", "וְגִיזִירִים", "לַמַּעֲרָכָה.", "אָסוּר", "בְהֶסְפֵּד", "וְתַעֲנִית", "וּמִלַּעֲשׂוֹת", "מְלָאכָה", "בוֹ", "בַיּוֹם."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayWork (leftPlaceWorks newPlaceWorks : Bool) : Bool := leftPlaceWorks && newPlaceWorks
abbrev woodOfferingDay : List String := ["funeral orations", "fasting", "work"]

theorem textualCase (a b : Bool) :
    ((words.drop 28).take 9 = ["נוֹתְנִין", "עָלָיו", "חוּמְרֵי", "הַמָּקוֹם", "שֶׁיָּצָא", "מִשָּׁם", "וְחוּמְרֵי", "הַמָּקוֹם", "שֶׁהָלַךְ"]) ∧
    (mayWork a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 100).take 6 = ["אָסוּר", "בְהֶסְפֵּד", "וְתַעֲנִית", "וּמִלַּעֲשׂוֹת", "מְלָאכָה", "בוֹ"]) ∧
    (woodOfferingDay.length = 3 ∧ "work" ∈ woodOfferingDay) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassoverEveWorkCustoms
