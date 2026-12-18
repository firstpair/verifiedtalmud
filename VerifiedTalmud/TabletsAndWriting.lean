import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:2. Compare the subjects and the outcomes of the two statements. The first concerns attempted flight and the second actual departure. -/
namespace Talmud.TabletsAndWriting
open Catalog

def words : List String := ["הלכה:", "כָּתוּב", "וַיִּשְׁכֹּן", "כְּבוֹד", "יי", "עַל", "הַר", "סִינַי", "וַיְכַסֵּהוּ", "הֶעָנָן", "שֵׁשֶׁת", "יָמִים", "וַיִּקְרָא", "אֶל", "מֹשֶׁה", "בַּיּוֹם", "הַשְּׁבִיעִי.", "וַיַּעַל", "מֹשֶׁה.", "שְׁבִיעִי", "שֶׁהוּא", "לַאַחַר", "הַדִּיבְּרוֹת", "וּתְחִילָּה", "לָאַרְבָּעִים.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "אַרְבָּעִין", "יוֹמִין", "אֲנָא", "מֵיעֲבֲד", "בְּטוּרָא", "כֵּיוָן", "שְׁהִגִּיעַ", "יוֹם", "אַרְבָּעִים", "וְלֹא", "בָא.", "מִיַּד", "וַיַּרְא", "הָעָם", "כִּי", "בוֹשֵׁשׁ", "מֹשֶׁה", "לָרֶדֶת", "מִ‌ן", "הָהָר.", "וְכֵיוָן", "שְׁהִגִּיעַ", "שֵׁשׁ", "שָׁעוֹת", "וְלֹא", "בָא.", "מִיַּד", "וַיִּקָּהֵל", "הָעָם", "עַל", "אַהֲרֹן", "וַיֹּאמְרוּ", "אֵלָיו", "קוּם", "עֲשֵׂה", "לָנוּ", "אֱלֹהִים", "אֲשֶׁר", "יֵלְכוּ", "לְפָנֵינוּ", "וגו׳.", "וַיֹּאמֶר", "יי", "אֶל", "מֹשֶׁה", "לֶךְ", "רֵד", "כִּי", "שִׁחֵת", "עַמְּךָ", "וגו׳.", "וַיִּשְׁמַע", "יְהוֹשֻׁעַ", "אֶת", "קוֹל", "הָעָם", "בְּרֵעֹה", "וַיֹּאמֶר", "אֶל", "מֹשֶׁה", "קוֹל", "מִלְחָמָה", "בַּמַּחֲנֶה.", "אָמַר", "מֹשֶׁה.", "אָדָם", "שֶׁהוּא", "עָתִיד", "לְהַנְהִיג", "שְׂרָרָה", "עַל", "שִׂשִּׁים", "רִיבּוֹא", "אֵינוֹ", "יוֹדֵעַ", "לְהַבְחִין", "בֵּין", "קוֹל", "לְקוֹל.", "וַיֹּאמֶר", "אֵין", "קוֹל", "עֲנוֹת", "גְּבוּרָה", "וְאֵין", "קוֹל", "עֲנוֹת", "חֲלוּשָׁה", "קוֹל", "עַנּוֹת", "אָנֹכִי", "שׁוֹמֵעַ.", "אָמַר", "רִבִּי", "יָסָא.", "קוֹל", "קִילוּס", "עֲבוֹדָה", "זָרָה", "אָנֹכִי", "שׁוֹמֵעַ.", "רִבִּי", "יוּדָן", "בְּשֵׁם", "רִבִּי", "יָסָא.", "אֵין", "כָּל", "דּוֹר", "וָדוֹר", "שֶׁאֵין", "בּוֹ", "אוּנְקִי", "אַחַת", "מֵחֶטִיוֹ", "שֶׁלְעֶגֶל.", "וַיְהִי", "כַּאֲשֶׁר", "קָרַב", "אֶל", "הַמַּחֲנֶה", "וַיַּרְא", "אֶת", "הָעֵגֶל", "וּמְחוֹלוֹת.", "רִבִּי", "חִלְקִיָּה", "בְשֵׁם", "רִבִּי", "אָחָא.", "מִיכָּן", "שֶׁלָּא", "יְהֵא", "אָדָם", "דָּן", "(עוּמָדוֹת)", "[אוּמָדוֹת].", "דָּרַשׁ", "מֹשֶׁה", "מִקַּל", "וָחוֹמֶר.", "מָה", "אִם", "פֶּסַח", "שֶׁהִיא", "מִצְוָה", "יְחִידִית", "נֶאֱמַר", "בּוֹ", "כָל", "עָרֵל", "לֹא", "יֹאכַל", "בּוֹ.", "הַתּוֹרָה", "שֶׁכָּל", "הַמִּצְווֹת", "כְּלוּלוֹת", "בָּהּ", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "וַיִּחַר", "אַף", "מֹשֶׁה", "וַיַּשְׁלֵךְ", "מִיָּדָיו", "אֶת", "הַלּוּחוֹת", "וַיְשַׁבֵּר", "אוֹתָם", "תַּחַת", "הָהָר.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "אָמַר", "לוֹ", "שֶׁיִּשְׁבְּרֵם.", "[שֶׁנֶּאֱמַר]", "וְאֶכְתֹּב", "עַל", "הַלּוּחוֹת", "אֶת", "הַדְּבָרִים", "אֲשֶׁר", "הָיוּ", "עַל", "הַלּוּחוֹת", "הָרִאשׁוֹנִים", "אֲשֶׁר", "שִׁיבַּרְתָּ.", "אָמַר", "לוֹ.", "יָפֶה", "עָשִׂיתָ", "שֶׁשִּׁיבַּרְתָּ.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן.", "הַלּוּחוֹת", "הָיוּ", "אוֹרְכָן", "שִׁשָּׁה", "טְפָחִים", "וְרָחְבָּן", "שְׁלֹשָׁה.", "וְהָיָה", "מֹשֶׁה", "תָפוּשׂ", "בִּטְפָחַיִים", "וְהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "בִּטְפָחַיִים", "וּטְפָחַיִים", "רֵיוַח", "בָּאֶמְצָע.", "כֵּיוָן", "שֶׁעָשׂוּ", "יִשְׂרָאֵל", "אוֹתוֹ", "מַעֲשֶׂה", "בִּיקֵּשׁ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְחוֹטְפָן", "מִיָּדוֹ", "שֶׁלְמֹשֶׁה.", "וְגָבְרָה", "יָדוֹ", "שֶׁלְמֹשֶׁה", "וְחָטְפָן", "מִמֶּנּוּ.", "הוּא", "שֶׁהַכָּתוּב", "מְשַׁבְּחוֹ", "בַּסּוֹף", "וְאוֹמַר", "וּלְכֹל", "הַיָּד", "הַחֲזָקָה.", "יְיֵא", "שְׁלָמָא", "עַל", "יָדָא", "דְגָבֵרָת", "עַל", "מִינָא.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יוֹסֵה", "בַּר", "אַבַּיי.", "[הַלּוּחוֹת]", "הָיוּ", "מְבַקְּשִׁין", "לִפְרוֹחַ", "וְהָיָה", "מֹשֶׁה", "תוֹפְשָׂן.", "[דִּכְתִיב]", "וָאֶתְפּוֹשׂ", "בִּשְׁנֵי", "הַלּוּחוֹת.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "נְחֶמְיָה.", "הַכְּתָב", "עַצְמוֹ", "פָרַח.", "רִבִּי", "עֶזְרָה", "בְשֵׁם", "רִבִּי", "יְהוּדָה", "בֵּירִבִּי", "סִימוֹן.", "הַלּוּחוֹת", "הָיוּ", "מַשּׂאוּי", "אַרְבָּעִים", "סְאָה", "וְהַכְּתָב", "הָיָה", "סוֹבִלָן.", "כֵּיוָן", "שֶׁפָּרַח", "הַכְּתָב", "כָּבְדוּ", "עַל", "יָדָיו", "שֶׁלְמֹשֶׁה", "וְנָפְלוּ", "וָנִשְׁתַּבְּרוּ."]

def compatible (sameSubject held left : Bool) := !(sameSubject && held && left)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 286).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-yose-b-abbai» then decide ((words.drop 289).take 4 = ["רִבִּי", "יוֹסֵה", "בַּר", "אַבַּיי."]) else
  if p = «moses» then decide ((words.drop 14).take 1 = ["מֹשֶׁה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 306).take 2 = ["רִבִּי", "נְחֶמְיָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 57).take 2 = ["עַל", "אַהֲרֹן"]) else
  if p = «joshua» then decide ((words.drop 79).take 2 = ["וַיִּשְׁמַע", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-assi» then decide ((words.drop 120).take 3 = ["אָמַר", "רִבִּי", "יָסָא."]) else
  if p = «rabbi-yudan» then decide ((words.drop 129).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «rebbi-hilqiah» then decide ((words.drop 153).take 2 = ["רִבִּי", "חִלְקִיָּה"]) else
  if p = «rav-aha» then decide ((words.drop 155).take 3 = ["בְשֵׁם", "רִבִּי", "אָחָא."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 203).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 229).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((words.drop 233).take 3 = ["בְּשֵׁם", "רִבִּי", "יוֹנָתָן."]) else
  if p = «rabbi-ezra» then decide ((words.drop 311).take 2 = ["רִבִּי", "עֶזְרָה"]) else
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((words.drop 314).take 4 = ["רִבִּי", "יְהוּדָה", "בֵּירִבִּי", "סִימוֹן."]) else
  false

theorem tension (s : Bool) :
    (participant «aaron» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rebbi-hilqiah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-abbai» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 294).take 6 = ["הָיוּ", "מְבַקְּשִׁין", "לִפְרוֹחַ", "וְהָיָה", "מֹשֶׁה", "תוֹפְשָׂן."] ∧
     (words.drop 308).take 3 = ["הַכְּתָב", "עַצְמוֹ", "פָרַח."]) ∧
    (compatible s true true = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem attempt (held : Bool) :
    (participant «aaron» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rebbi-hilqiah» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «rabbi-ezra» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-abbai» = true ∧
     inPassage «moses» = true ∧
     (words.drop 294).take 3 = ["הָיוּ", "מְבַקְּשִׁין", "לִפְרוֹחַ"] ∧
     (words.drop 301).take 3 = ["וָאֶתְפּוֹשׂ", "בִּשְׁנֵי", "הַלּוּחוֹת."]) ∧
    (compatible true held false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases held <;> decide

end Talmud.TabletsAndWriting
