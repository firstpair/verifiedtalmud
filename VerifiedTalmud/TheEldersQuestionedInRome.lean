import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:7:1, 4:7:2. Assume the useful heavenly bodies must survive and the dispensable idol is to disappear. The objectors could read selective survival as endorsement. Zeira and Mana return to the status of the sun and moon in the following exchange. Separate the natural outcome from the later reckoning. With growth fixed, changing responsibility leaves growth untouched and distinguishes the outcomes. Naḥman’s reports from Mana also speak of a future outcome for idolatry. -/
namespace Talmud.TheEldersQuestionedInRome
open Catalog

def paragraph1 : List String := ["משנה:", "שָׁאֲלוּ", "אֶת", "הַזְּקֵנִים", "בְּרוֹמֵי", "אִם", "אֵין", "רְצוֹנוֹ", "בַּעֲבוֹדָה", "זָרָה", "לָמָּה", "אֵינוֹ", "מְבַטְּלָהּ.", "אָמְרוּ", "לָהֶן", "אִילּוּ", "לְדָבָר", "שֶׁאֵין", "צוֹרֶךְ", "לָעוֹלָם", "בּוֹ", "הָיוּ", "עוֹבְדִין", "הָיָה", "מְבַטְּלוֹ.", "הֲרֵי", "הֵן", "עוֹבְדִין", "לַחַמָּה", "וְלַלְּבָנָה", "וְלַכּוֹכָבִים", "וְלַמַּזָּלוֹת", "לְהָרִים", "וְלִגְבָעוֹת.", "יְאַבֵּד", "עוֹלָמוֹ", "מִפְּנֵי", "הַשּׁוֹטִין.", "אָמְרוּ", "לָהֶן", "אִם", "כֵּן", "יְאַבֵּד", "דָּבָר", "שֶׁאֵין", "צוֹרֶךְ", "לָעוֹלָם", "בּוֹ", "וִיקַיֵּים", "דָּבָר", "שֶׁצּוֹרֶךְ", "הָעוֹלָם", "בּוֹ.", "אָמְרוּ", "לָהֶן", "אַף", "אָנוּ", "מַחֲזִיקִין", "יְדֵי", "עוֹבְדֵיהֶם", "שֶׁל", "אֵילּוּ", "שֶׁאוֹמְרִים", "תֵּדְעוּ", "שֶׁהֵן", "אֱלוֹהוֹת", "שֶׁהֲרֵי", "אֵילּוּ", "בָטְלוּ", "וְאֵילּוּ", "וְאֵילּוּ", "לֹא", "בָטְלוּ:"]
def paragraph2 : List String := ["הלכה:", "שָׁאֲלוּ", "אֶת", "הַזְּקֵינִים", "בְּרוֹמֵי", "כול׳.", "גָּזַל", "זֶרַע", "וְזָרַע", "אֵין", "סוֹפוֹ", "לִצְמֹחַ.", "הַבָּא", "עַל", "אֵשֶׁת", "אִישׁ", "אֵין", "סוֹפוֹ", "לְהוֹלִיד", "מַמְזֵר.", "אֶלָּא", "הַנִּיחוּ", "לָעוֹלָם", "שֶׁיִּנְהוֹג", "כְּמִנְהֲגוֹ.", "שׁוֹטִים", "שֶׁקִּילְקְלוּ", "עֲתִידִין", "לִיתֵּן", "דִּין", "וְחֶשְׁבּוֹן."]
def context4s7p3 : List String := ["אָמַר", "רִבִּי", "זְעוּרָא.", "אִילּוּ", "הֲוָה", "כְתִיב", "כְּמוֹהֶם", "יִהְיוּ", "עוֹבְדֵיהֶם", "קַשְׁיָא.", "עוֹבְדֵי", "הַחַמָּה", "כַחַמָּה", "וְעוֹבְדֵי", "הַלְּבָנָה", "כַלְּבָנָה.", "אֶלָּא", "כְּמוֹהֶם", "יִהְיוּ", "עוֹשֵׂיהֶם.", "אָמַר", "רִבִּי", "מָנָא.", "אִילּוּ", "כְתִיב", "כְּמוֹהֶם", "יִהְיוּ", "עוֹבְדֵיהֶם", "לֹא", "קַשְׁיָא.", "דִּכְתִיב", "וְחָפְרָה", "הַלְּבָנָה", "וּבוֹשָׁה", "הַחַמָּה.", "רִבִּי", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "עֲתִידָה", "עֲבוֹדָה", "זָרָה", "לִהְיוֹת", "בָּאָה", "וְרוֹקֶקֶת", "בִּפְנֵי", "עוֹבְדֶיהָ", "וּמְבַיְישָׁתָן", "וּבְטֵילָה", "מִן", "הָעוֹלָם.", "וּמַה", "טַעַם.", "יֵבוֹשׁוּ", "כָּל", "עוֹבְדֵי", "פֶסֶל.", "רִבִּי", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "עֲתִידָה", "עֲבוֹדָה", "זָרָה", "לִהְיוֹת", "בָּאָה", "וְכוֹרַעַת", "לִפְנֵי", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "וּבְטֵילָה", "מִן", "הָעוֹלָם.", "וּמַה", "טַעַם.", "יִשְׁתַּחֲווּ", "לוֹ", "כָּל", "אֱלֹהִים."]
def words : List String := paragraph1 ++ paragraph2

def objection (sunSurvives idolSurvives : Bool) := sunSurvives && !idolSurvives
def orderOfWorld (seedGrows mustAnswer : Bool) := (seedGrows, mustAnswer)

def inPassage (p : Person) : Bool :=
  if p = «elders-questioned-in-rome» then decide ((words.drop 3).take 2 = ["הַזְּקֵנִים", "בְּרוֹמֵי"]) else
  if p = «rav-zera» then decide ((context4s7p3.drop 1).take 2 = ["רִבִּי", "זְעוּרָא."]) else
  if p = «mana-idols» then decide ((context4s7p3.drop 20).take 3 = ["אָמַר", "רִבִּי", "מָנָא."]) else
  if p = «nahman-mana-idols» then decide ((context4s7p3.drop 35).take 3 = ["רִבִּי", "נַחְמָן", "בְּשֵׁם"]) else
  false

theorem selectiveDestruction (u k : Bool) :
    (inPassage «elders-questioned-in-rome» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «mana-idols» = true ∧
     (context4s7p3.drop 31).take 4 = ["וְחָפְרָה", "הַלְּבָנָה", "וּבוֹשָׁה", "הַחַמָּה."] ∧
     (words.drop 34).take 4 = ["יְאַבֵּד", "עוֹלָמוֹ", "מִפְּנֵי", "הַשּׁוֹטִין."] ∧
     (words.drop 55).take 7 = ["אַף", "אָנוּ", "מַחֲזִיקִין", "יְדֵי", "עוֹבְדֵיהֶם", "שֶׁל", "אֵילּוּ"]) ∧
    ((objection u k = false ∧ u = true) ↔ u = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem ordinaryConsequences (g : Bool) :
    (inPassage «elders-questioned-in-rome» = true ∧
     inPassage «nahman-mana-idols» = true ∧
     inPassage «mana-idols» = true ∧
     (words.drop 79).take 6 = ["גָּזַל", "זֶרַע", "וְזָרַע", "אֵין", "סוֹפוֹ", "לִצְמֹחַ."] ∧
     (words.drop 94).take 4 = ["הַנִּיחוּ", "לָעוֹלָם", "שֶׁיִּנְהוֹג", "כְּמִנְהֲגוֹ."] ∧
     (words.drop 100).take 4 = ["עֲתִידִין", "לִיתֵּן", "דִּין", "וְחֶשְׁבּוֹן."]) ∧
    ((orderOfWorld g true).1 = (orderOfWorld g false).1 ∧ orderOfWorld g true ≠ orderOfWorld g false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheEldersQuestionedInRome
