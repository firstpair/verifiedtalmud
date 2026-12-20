import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheHareInTheBabylonianList
import VerifiedTalmud.Translators
import VerifiedTalmud.TwoFathersInTheFiveDesignations
import VerifiedTalmud.HagiraDivisibleNames
/-! 1:9:15, 1:9:16, 1:9:17. Compare the actual spellings, retaining only Hebrew letters. The replacement agrees with Megillah 9b. Arnevta, the mother’s name here, has a final aleph beyond Arnevet, the wife’s name there. The two passages refer to different relationships. Compare a prefix, a suffix and an incomplete name. In the third case ask whether the fragment occurs independently as a name. Apply only one positional category at a time. Yose names the Ḥagira family as scribes at the start of this paragraph. Check its later list of spellings independently. The fourth item has the letters of the two-word patronymic in Sanhedrin 82b. The last two divisible examples each have two words. These index entries need no identification of the individual bearers. -/
namespace Talmud.NamesAndLettersInJerusalemMegillah
open Catalog

set_option maxRecDepth 4096

def paragraph15 : List String := ["שְׁלֹשָׁה", "עָשָׂר", "דָּבָר", "שִׁינּוּ", "חֲכָמִים", "לְתַלְמַי", "הַמֶּלֶךְ.", "כָּתְבוּ", "לֹו.", "אֱלֹהִים", "בָּרָא", "בְרֵאשִׁית.", "אֶעֱשֶׂה", "אָדָם", "בְּצֶלֶם", "וּבִדְמוּת.", "זָכָר", "וּנְקוּבָיו", "בְּרָאָם.", "וַיכַל", "בַּשִּׁישִׁי", "וַיִּשְׁבּוֹת", "בַּשְּׁבִיעִי.", "הָבָה", "אֵרְדָה.", "וַתִּצְחַק", "שָׂרָה", "בִּקְרוֹבֶיהָ", "לֵאמֹר.", "כִּי", "בְאַפָּם", "הָרְגוּ", "שׁוֹר", "וּבִרְצוֹנָם", "עִקְרוּ", "אָבוּס.", "וַיִּקַּח", "מֹשֶׁה", "אֶת", "אִשְׁתּוֹ", "וְאֶת", "בַָּנָיו", "וַיַּרְכִּיבֵם", "עַל", "נוֹשְׂאֵי", "בְנֵי", "אָדָם.", "וּמוֹשַׁב", "בְּנֵי", "יִשְׂרָאֵל", "אֲשֶׁר", "יָשְׁבוּ", "בְמִצְרַיִם", "וּבְכָל", "הָאֲרָצוֹת", "שְׁלֹשִׁים", "שָׁנָה", "וְאַרְבַּע", "מְאוֹת", "שָׁנָה.", "וְאֶת", "הָאַרְנֶבֶת", "אֶת", "צְעִירַת", "הָרַגְלַיִם.", "אִמּוֹ", "שֶׁלְתַּלְמַי", "הַמֶּלֶךְ", "אַרְנַבְתָּא", "הֲוָות", "שְׁמָהּ.", "לֹא", "חֶמֶד", "אֶחָד", "מֵהֶם", "נָשָׂאתִי.", "אֲשֶׁר", "חָלַק", "יי", "אֱלֹהֶיךָ", "אוֹתָם", "לְהָאִיר", "לְכֹל", "הָעַמִּים", "תַּחַת", "כָּל", "הַשָּׁמָיִם.", "אֲשֶׁר", "לֹא", "צִוִּיתִי", "לָאוּמּוֹת", "לְעָבְדָם."]
def paragraph16 : List String := ["כָּל", "הָאוֹתוֹת", "הַכְּתוּבִים", "עִם", "הַשֵּׁם", "מִלְּפָנָיו", "הֲרֵי", "אֵילּוּ", "חוֹל", "וְנִמְחָקִין.", "כְּגוֹן", "לַיי", "בַּיי", "מִיי", "כַּיי", "שֶׁיי.", "שֶׁכֵּן", "מָצָאנוּ", "בַּצִּיץ", "שֶׁהוּא", "מוּבְדָּל", "מִמֶּנּוּ.", "קוֹדֶשׁ", "לַמֵ״ד", "מִלְּמַטָּן", "וְהַשֵּׁם", "מִלְּמַעֲלָן.", "כָּל", "הָאוֹתוֹת", "הַכְּתוּבִים", "עִם", "הַשֵּׁם", "מֵאַחוֹרָיו", "הֲרֵי", "אֵילּוּ", "קוֹדֶשׁ", "וְאֵינָן", "נִמְחָקִין.", "כְּגוֹן", "אֱלֹהֵינוּ", "אֱלֹהֵיכֶם.", "אֵילּוּ", "שֵׁמוֹת", "שֶׁאֵינָן", "נִמְחָקִין.", "הַכּוֹתֵב", "אֶת", "הַשֵּׁם", "בְּאַרְבַּע", "אוֹתִיּוֹת.", "בְּיוּ״ד", "וּבְהֵ״א.", "בָּאֲלֶ״ף", "וּבָדַלֶ״ת.", "אֵל", "אֱלֹהִים", "אֱלֹהֶיךָ", "אֱלֹהֵי", "אֱלֹהֵינוּ", "אֱלֹהֵיכֶם", "שַׁדַּי", "צְבָאוֹת", "אֶהְיֶה", "אֲשֶׁר", "אֶהְיֶה.", "כָּתַב", "אֲלֶ״ף", "דַלֶ״ת", "מֵיי.", "אֲלֶ״ף", "הֵ״א", "מֵאֶהְיֶה.", "שִׁי״ן", "דַּלֶ״ת", "מִשַּׁדַּי.", "צֲדֵ״י", "בֵי״ת", "מִצְּבָאוֹת.", "הֶרֵי", "אֵילּוּ", "נִמְחָקִין", "וּמוֹחֵק", "אֶת", "טְּפֵילוֹתֵיהֶם.", "לֵאלֹהִים", "מוֹחֶק", "אֶת", "לַמֵ״ד.", "לַיי", "מוֹחֶק", "אֶת", "לַמֵד.", "כָּתַב", "יוּד", "הֵ״א", "מֵאַרְבַּע", "אוֹתִיּוֹת.", "אֲלֶ״ף", "לָמֵד", "מֵאֱלֹהִים", "אֵינוֹ", "נִמְחָק.", "כְּלָלוֹ", "שֶׁלְדָּבָר.", "כַּל", "שֶׁכְּיוֹצֵא", "בוֹ", "שֵׁם", "מִתְקַיֵים", "בְּמָקוֹם", "אַחֵר", "אֵינוֹ", "נִמְחָק."]
def paragraph17 : List String := ["תַּנֵּי.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "שֶׁלְּבֵית", "חֲגִירָה", "כּוֹתְבָנִים", "אוּמָּנִים", "הָיוּ", "בִירוּשָׁלִַם.", "הָיוּ", "מוֹחֲקִין", "צְבָאוֹת.", "שֶׁכֵּן", "הוּא", "שֵׁם", "חוֹל", "בְּמָקוֹם", "אַחֵר.", "וּפָקְדוּ", "שָׂרֵי", "צְבָאוֹת", "בְּרֹאשׁ", "הָעָם.", "כָּל", "הַשֶּׁמוֹת", "הַכְּתוּבִים", "בְּאָבִינוּ", "אַבְרָהָם", "קוֹדֶשׁ", "חוּץ", "מֵאֶחָד", "שֶׁהוּא", "חוֹל.", "וַיְהִי", "כַּאֲשֶׁר", "הִתְעוּ", "אוֹתִי", "אֱלֹהִים", "מִבֵּית", "אָבִי.", "וְיֵשׁ", "אוֹמְרִים.", "אַף", "הוּא", "קוֹדֶשׁ.", "שֶׁאִילוּלֵי", "אֱלֹהִים", "כְּבָר", "הִתְעוּ", "אוֹתִי.", "כָּל", "הַשֵּׁמוֹת", "הַכְּתוּבִים", "בְּמִיכָה", "אַף", "עַל", "פִּי", "שֶׁהֵן", "כְּתוּבִין", "בְּיוּ״ד", "וּבְהֵ״א", "הֲרֵי", "אֵילּוּ", "חוֹל", "חוּץ", "מֵאֶחָד", "שֶׁהוּא", "קוֹדֶשׁ.", "כָּל", "יְמֵי", "הֱיוֹת", "בֵּית", "הָאֱלֹהִים", "בְּשִׁילֹה.", "כָּל", "הַשֵּׁמוֹת", "הַכְּתוּבִים", "בְּנָבוֹת", "אַף", "עַל", "פִּי", "שֶׁהֵן", "כְּתוּבִים", "בְּאֲלֵ״ף", "לַמֵד", "הֲרֵי", "אֵילּוּ", "קוֹדֶשׁ.", "בֵּרַךְ", "נָבוֹת", "אֱלֹהִים", "וָמֶלֶךְ.", "אֲבָל", "חַנּוּן", "וְרַחוּם", "אֶרֶךְ", "אַפַּיִם", "וְרַב", "חֶסֶד", "מֶלֶךְ", "מְלָכִים", "מְרוֹמָם", "וְגָדוֹל", "וְנוֹרָא", "וְעֶלְיוֹן", "אַדִּיר", "צַדִּיק", "יָשָׁר", "חָסִיד", "תָּמִים", "גִּיבּוֹר", "הֲרֵי", "אֵילּוּ", "חוֹל.", "אֵילּוּ", "שֵׁמוֹת", "שֶׁאֵינָן", "נֶחֱלָקִין.", "עַמִּיאֵל", "עַמִּישַׁדָּי", "צוּרִיאֵל", "צוּרִישַׁדַּי", "גַּמְלִיאֵל", "פְּדָהצוּר", "פְּדַהאֵל", "אֵינָן", "נֶחֱלָקִין.", "אֵילּוּ", "שֵׁמוֹת", "שֶׁהֵן", "נֶחֱלָקִין.", "בֵּית", "אֵל", "בֵּית", "אָוֶן", "וְחָרָה", "אַף", "וְחָרָה", "אַפִּי", "פּוֹטִי", "פֶרַע", "צָפְנַת", "פַּעְנֵחַ."]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17

open TheHareInTheBabylonianList
def replacement := (paragraph15.drop 62).take 3
def royalName := (paragraph15.drop 68).take 1
def canErase (before after independent : Bool) :=
  if before then true else if after then false else !independent
def seven := (paragraph17.drop 119).take 7
def asWritten := seven.map fun w => String.ofList (letters [w])
def single := (paragraph17.drop 122).take 1
def pairs := (paragraph17.drop 140).take 4

def inPassage (p : Person) : Bool :=
  if p = «king-ptolemy» then decide ((words.drop 5).take 2 = ["לְתַלְמַי", "הַמֶּלֶךְ."]) else
  if p = «arnevta-mother-of-ptolemy» then decide ((words.drop 65).take 6 = ["אִמּוֹ", "שֶׁלְתַּלְמַי", "הַמֶּלֶךְ", "אַרְנַבְתָּא", "הֲוָות", "שְׁמָהּ."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 206).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  if p = «family-of-hagira» then decide ((words.drop 209).take 2 = ["שֶׁלְּבֵית", "חֲגִירָה"]) else
  if p = «amiel-spelling» then decide ((words.drop 324).take 1 = ["עַמִּיאֵל"]) else
  if p = «amishadday» then decide ((words.drop 325).take 1 = ["עַמִּישַׁדָּי"]) else
  if p = «zuriel» then decide ((words.drop 326).take 1 = ["צוּרִיאֵל"]) else
  if p = «zuri-shaddai» then decide ((words.drop 327).take 1 = ["צוּרִישַׁדַּי"]) else
  if p = «gamliel-spelling» then decide ((words.drop 328).take 1 = ["גַּמְלִיאֵל"]) else
  if p = «pedahzur» then decide ((words.drop 329).take 1 = ["פְּדָהצוּר"]) else
  if p = «pedahel» then decide ((words.drop 330).take 1 = ["פְּדַהאֵל"]) else
  if p = «poti-phera» then decide ((words.drop 345).take 2 = ["פּוֹטִי", "פֶרַע"]) else
  if p = «zaphnath-paaneah» then decide ((words.drop 347).take 2 = ["צָפְנַת", "פַּעְנֵחַ."]) else
  false

theorem termAndRelative :
    (inPassage «king-ptolemy» = true ∧
     inPassage «arnevta-mother-of-ptolemy» = true ∧
     (words.drop 0).take 7 = ["שְׁלֹשָׁה", "עָשָׂר", "דָּבָר", "שִׁינּוּ", "חֲכָמִים", "לְתַלְמַי", "הַמֶּלֶךְ."] ∧
     (words.drop 60).take 11 = ["וְאֶת", "הָאַרְנֶבֶת", "אֶת", "צְעִירַת", "הָרַגְלַיִם.", "אִמּוֹ", "שֶׁלְתַּלְמַי", "הַמֶּלֶךְ", "אַרְנַבְתָּא", "הֲוָות", "שְׁמָהּ."]) ∧
    (letters replacement = letters rendering ∧ letters royalName = letters personal ++ ['א'] ∧ (Translators.entries «king-ptolemy» .jerusalem)[9]? = some .hare ∧ (Translators.entries «king-ptolemy» .babylon)[14]? = some .hare) := by
  refine ⟨by decide, ?_⟩
  decide

theorem attachedLetters (i : Bool) :
    ((words.drop 92).take 10 = ["כָּל", "הָאוֹתוֹת", "הַכְּתוּבִים", "עִם", "הַשֵּׁם", "מִלְּפָנָיו", "הֲרֵי", "אֵילּוּ", "חוֹל", "וְנִמְחָקִין."] ∧
     (words.drop 119).take 11 = ["כָּל", "הָאוֹתוֹת", "הַכְּתוּבִים", "עִם", "הַשֵּׁם", "מֵאַחוֹרָיו", "הֲרֵי", "אֵילּוּ", "קוֹדֶשׁ", "וְאֵינָן", "נִמְחָקִין."] ∧
     (words.drop 196).take 9 = ["כַּל", "שֶׁכְּיוֹצֵא", "בוֹ", "שֵׁם", "מִתְקַיֵים", "בְּמָקוֹם", "אַחֵר", "אֵינוֹ", "נִמְחָק."]) ∧
    (canErase true false i ≠ canErase false true i ∧ (canErase false false i = canErase false true i ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem joinedSpelling :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «family-of-hagira» = true ∧
     inPassage «amiel-spelling» = true ∧
     inPassage «amishadday» = true ∧
     inPassage «zuriel» = true ∧
     inPassage «zuri-shaddai» = true ∧
     inPassage «gamliel-spelling» = true ∧
     inPassage «pedahzur» = true ∧
     inPassage «pedahel» = true ∧
     inPassage «poti-phera» = true ∧
     inPassage «zaphnath-paaneah» = true ∧
     (words.drop 206).take 9 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר.", "שֶׁלְּבֵית", "חֲגִירָה", "כּוֹתְבָנִים", "אוּמָּנִים", "הָיוּ", "בִירוּשָׁלִַם."] ∧
     (words.drop 320).take 13 = ["אֵילּוּ", "שֵׁמוֹת", "שֶׁאֵינָן", "נֶחֱלָקִין.", "עַמִּיאֵל", "עַמִּישַׁדָּי", "צוּרִיאֵל", "צוּרִישַׁדַּי", "גַּמְלִיאֵל", "פְּדָהצוּר", "פְּדַהאֵל", "אֵינָן", "נֶחֱלָקִין."] ∧
     (words.drop 333).take 4 = ["אֵילּוּ", "שֵׁמוֹת", "שֶׁהֵן", "נֶחֱלָקִין."] ∧
     (words.drop 345).take 4 = ["פּוֹטִי", "פֶרַע", "צָפְנַת", "פַּעְנֵחַ."]) ∧
    (asWritten = HagiraDivisibleNames.unsplit ∧ asWritten.Nodup ∧ asWritten[3]? = some (String.ofList (letters TwoFathersInTheFiveDesignations.lastPatronymic)) ∧ single.length = 1 ∧ TwoFathersInTheFiveDesignations.lastPatronymic.length = 2 ∧ pairs.length = 4 ∧ HagiraDivisibleNames.splitName "פוטי" "פרע" = true ∧ HagiraDivisibleNames.splitName "צורי" "שדי" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamesAndLettersInJerusalemMegillah
