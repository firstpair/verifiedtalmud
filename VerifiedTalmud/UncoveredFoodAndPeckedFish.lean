import VerifiedTalmud.Catalog
/-! 8:3:30–33. The second flag marks produce in the house. The first measure of time is given by Rabbi Mana bar Tanḥum in the name of a Rabbi Ḥanina, who is not identified here; Rabbi Lazar son of Rabbi Yose and Rabbi Ba are also left unidentified. Version 1 is Rabbi Yona’s report; version 2, of Rabbi Ḥizkiya and Rabbi Tavi, limits the ruling to a living fish. -/
namespace Talmud.UncoveredFoodAndPeckedFish
open Catalog

def paragraph30 : List String := ["וְעַד", "הֵיכָן.", "רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "בְּשֵׁם", "רִבִּי", "חֲנִינָה", "עַד", "כְּדֵי", "שֶׁתִּפְרַח", "הַבֹּרִית.", "רִבִּי", "לָעְזָר", "בְּרִבִּי", "יוֹסֵי", "בְשֵׁם", "רַב", "עַד", "כְּדֵי", "שֶׁיֵּעָשׂוּ", "כְרַגְלֵּי", "הָאַוָוז.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "מִכֵּיוָן", "שֶׁהוּתָּר", "מַה", "שֶׁבַּשָּׂדֶה", "הוּתָּר", "מַה", "שֶׁבַּבַּיִת.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה", "הַגִּילּוּיִין", "נוֹהֲגִין", "בֵּין", "בָּאָרֶץ", "בֵּין", "בְּחוּצָה", "לָאָרֶץ", "בֵּין", "בִּימוֹת", "הַחַמָּה", "בֵּין", "בִּימוֹת", "הַגְּשָׁמִים."]
def paragraph31 : List String := ["אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "מָאן", "תַּנָּא", "נִיקּוּרִין.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "הַנָּחָשׁ", "שֶׁהוּא", "מֵקִיא.", "אָמַר", "רִבִּי", "יוֹנָה", "מַה", "אַפָּכְלָן", "מִצְוֹת", "גַּבֵּי", "נִיקּוּרִין."]
def paragraph32 : List String := ["וְלֹא", "כֵן", "תַּנֵּי", "רָאָה", "צִיפּוֹר", "נוֹקֶרֶת", "בִּתְאֵינָה", "וְעַכְבָּר", "בָּאֲבַטִּיחַ", "הַרֵי", "זֶה", "אָסוּר.", "אֲנִי", "אוֹמֵר", "מָקוֹם", "הַנֶּקֶר", "אָכְלוּ.", "וְאָמַר", "רִבִּי", "בָּא", "דְהוּא", "אָמַר", "נָחָשׁ", "חוֹזֵר", "וּמֵקִיא.", "אָמַר", "רִבִּי", "יוֹנָה", "מַה", "אַפָּכְיי", "לָהֶן", "לְמִצְוֹת", "לְגַבֵּי", "נִיקּוּרִין", "וּלְעִנְיַין", "טְרֵיפָה.", "וְאָמַר", "רִבִּי", "בָּא", "בְשֵׁם", "רַבָּנִין", "דְּתַמָּן", "שְׁחָטָהּ", "וְחָטְפוּ", "זְאֵיבִים", "בְּנֵי", "מֵיעֵיהָ", "כְּשֵׁירָה", "שֶׁחֶזְקַת", "בְּנֵי", "מֵעַיִם", "כּוֹשֶׁר.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "נִיקְּבוּ.", "חֶזְקַת", "בְּנֵי", "מֵעַיִים", "כּוֹשֶׁר.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "חוֹמֶר", "הוּא", "בְּסַכָּנַת", "נְפָשׁוֹת", "וְיָרְדוּ", "בְנִיקּוּרִין", "כְּרַבָּן", "גַּמְלִיאֵל."]
def paragraph33 : List String := ["תַּנֵּי", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "אוֹכֵל", "אָדָם", "תְּאֵנִים", "וָעֲנָבִים", "בַּלַּיְלָה", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "שֶׁנֶּאֱמַר", "שׁוֹמֵר", "פְּתָאִים", "יי.", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רַב", "דַּג", "נִיקּוֹר", "אָסוּר.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "טָבִי", "בְשֵׁם", "רַב", "דַּג", "נִיקּוֹר", "חַי", "אָסוּר.", "וּמְלִיחַ", "עַל", "יְדֵי", "מְלִיחָה", "מִתְחַלְחֵל.", "מֵת", "נוֹטֵל", "מְקוֹם", "הַנֶּקֶר."]

def words : List String := paragraph30 ++ paragraph31 ++ paragraph32 ++ paragraph33
abbrev released (fieldReleased inHouse : Bool) := fieldReleased
abbrev fishForbidden (version : Nat) (pecked alive : Bool) := pecked && (decide (version = 1) || alive)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-mana-b-tanhum» then decide ((words.drop 2).take 4 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 25).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 37).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 53).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 60).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-yonah» then decide ((words.drop 68).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 148).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 169).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rebbi-tebi» then decide ((words.drop 171).take 2 = ["רִבִּי", "טָבִי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-mana-b-tanhum» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rebbi-tebi» = true ∧
     (words.drop 2).take 7 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "בְּשֵׁם", "רִבִּי", "חֲנִינָה"] ∧
     (words.drop 29).take 7 = ["מִכֵּיוָן", "שֶׁהוּתָּר", "מַה", "שֶׁבַּשָּׂדֶה", "הוּתָּר", "מַה", "שֶׁבַּבַּיִת."]) ∧
    (released true h = true ∧ released false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-mana-b-tanhum» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rebbi-tebi» = true ∧
     (words.drop 162).take 7 = ["רִבִּי", "יוֹנָה", "בְשֵׁם", "רַב", "דַּג", "נִיקּוֹר", "אָסוּר."] ∧
     (words.drop 175).take 4 = ["דַּג", "נִיקּוֹר", "חַי", "אָסוּר."]) ∧
    (fishForbidden 1 true a = true ∧ (fishForbidden 2 true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UncoveredFoodAndPeckedFish
