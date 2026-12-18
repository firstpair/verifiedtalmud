import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:12:2. The comparison of Samuel and Gideon illustrates why an act allowed by special dispensation cannot alone prove general permission. Both possible general rules fit the observation exactly when an exception applies. Even two permitted precedents fail to force a general rule if both can be exceptional. A single nonexceptional precedent removes that ambiguity. -/
namespace Talmud.SamuelGideonAndTheInferenceFromExceptions
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "אָז", "יִבְנֶה", "יְהוֹשֻׁעַ", "מִזְבֵּחַ", "לַיי", "אֱלֹהֵי", "יִשְׂרָאֵל", "בְּהַר", "עֵיבָל.", "אֵין", "לִי", "אֶלָּא", "הַר", "עֵיבָל.", "שִׁילֹו", "מְנַיִין.", "וַיִּקַּח", "שְׁמוּאֵל", "טְלֵה", "חָלָב", "אֶחָד", "וַיַּעֲלֵהוּ", "עוֹלָה", "כָּלִיל", "לַיי.", "אָמַר", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא.", "שָׁלשׁ", "עֲבֵירוֹת", "הוּתְּרוּ", "בְשֵׂייוֹ", "שֶׁלְשְׁמוּאֵל.", "הוּא", "(ועירו)", "[וְעוֹרוֹ]", "וּמְחוּסָּר", "זְמַן", "וְלֵוִי", "הָיָה.", "אָמַר", "רִבִּי", "יֹוסֵה.", "אִין", "מִן", "הָדָא", "לֵית", "שְׁמַע", "מִינָהּ", "כְּלוּם.", "דְּאָמַר", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא.", "שֶׁבַע", "עֲבֵירוֹת", "הוּתְּרוּ", "בְּפָרוֹ", "שֶׁלְגִּדְעוֹן.", "אֲבָנִים", "פְּסוּלוֹת", "וַעֲצֵי", "אֲשֵׁירָה", "וּמוּקְצָה", "וְנֶעֱבַד", "וְלַיְלָה", "וְזָר", "וְאִיסּוּר", "בָּמָה.", "מָאן", "דְּבָעֵי", "יִשְׁמְעִינָהּ", "טַבָּאוּת", "מִן", "הַהִיא", "דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "וּתְשׁוּבָתוֹ", "הָרָמָתָה", "כִּי", "שָׁם", "בֵּיתוֹ", "וְשָׁם", "שָׁפָט", "אֶת", "יִשְׂרָאֵל", "וַיִּבֶן", "שָׁם", "מִזְבֵּחַ", "לַיי.", "כָּתוּב", "וַיָּרֶם", "הַטַּבָּח", "אֶת", "הַשּׁוֹק", "וְהֶעָלֶיהָ", "וַיָּשֶׂם", "לִפְנֵי", "שָׁאוּל", "וגו׳.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "אָמַר.", "שֻׁקָּא", "וְשׁוֹפָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "שֻׁקָּא", "וְאַלְיָה.", "רִבִּי", "לָעְזָר", "אָמַר.", "חֲזֶה", "וְשׁוֹק.", "דְּאָמַר", "רִבִּי", "לָעְזָר.", "חֲזֶה", "וְשׁוֹק", "לַכֹּהֲנִים", "בְּבָמָה", "גְדוֹלָה", "וְלַבַּעֲלִים", "בְּבָמָה", "קְטַנָּה.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "עוֹר", "הָעוֹלָה", "לַכֹּהֲנִים", "בְּבָמָה", "גְדוֹלָה", "וְלַבַּעֲלִים", "בְּבָמָה", "קְטַנָּה.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רַב", "יִרְמְיָה.", "תְּרוּמַת", "תּוֹדָה", "לַכֹּהֲנִים", "בְּבָמָה", "גְדוֹלָה", "וְלַבַּעֲלִים", "בְּבָמָה", "קְטַנָּה.", "רִבִּי", "יֹוחָנָן", "בָּעֵי.", "הַלַּיְלָה", "מָהוּ", "שֵׁיְּהֵא", "כָשֵׁר", "בַּבָּמָה.", "הָתִיב", "רִבִּי", "לָעְזָר.", "וְהָכְתִיב", "וַיֹּאמֶר", "שָׁאוּל", "פּוּצוּ", "בָעָם", "וַאֲמַרְתֶּם", "לָהֶם", "הַגִּישׁוּ", "אֵלַי", "אִישׁ", "שׁוֹרוֹ", "וגו׳.", "וּכְתִיב", "וַיַּגִּידוּ", "לְשָׁאוּל", "לֵאמֹר", "הִנֵּה", "הָעָם", "חוֹטִאים", "לַיִהֹוָה", "לֶאֱכוֹל", "עַל", "הַדָּם", "וגו׳.", "הָא", "כֵיצַד.", "הַלַּיְלָה", "לַחוּלִין", "וְהַיּוֹם", "לַמּוּקְדָּשִׁין.", "כַּד", "שָׁמַע", "רִבִּי", "יוֹחָנָן", "אָמַר.", "יָפֶה", "לִימְּדָנוּ", "רִבִּי", "לָעְזָר."]

def permitted (rule exceptionCase : Bool) := rule || exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 35).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא."]) else
  if p = «samuel-(prophet)» then decide ((words.drop 26).take 1 = ["שְׁמוּאֵל"]) else
  if p = «gideon» then decide ((words.drop 70).take 1 = ["שֶׁלְגִּדְעוֹן."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-marya» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָיה"]) else
  if p = «joshua» then decide ((words.drop 10).take 2 = ["יִבְנֶה", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 51).take 3 = ["אָמַר", "רִבִּי", "יֹוסֵה."]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 87).take 4 = ["דְּרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  if p = «king-saul» then decide ((words.drop 111).take 2 = ["לִפְנֵי", "שָׁאוּל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 168).take 3 = ["רִבִּי", "יֹוחָנָן", "בָּעֵי."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 176).take 3 = ["הָתִיב", "רִבִּי", "לָעְזָר."]) else
  if p = «rav-zera» then decide ((words.drop 155).take 4 = ["רִבִּי", "זְעוּרָה", "בְשֵׁם", "רַב"]) else
  if p = «rav-jeremiah-thanksgiving» then decide ((words.drop 157).take 3 = ["בְשֵׁם", "רַב", "יִרְמְיָה."]) else
  false

theorem textualCase (x : Bool) :
    (participant «rabbi-yohanan-b-marya» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «king-saul» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-jeremiah-thanksgiving» = true) ∧
    ((inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 39).take 5 = ["שָׁלשׁ", "עֲבֵירוֹת", "הוּתְּרוּ", "בְשֵׂייוֹ", "שֶׁלְשְׁמוּאֵל."] ∧
     (words.drop 66).take 5 = ["שֶׁבַע", "עֲבֵירוֹת", "הוּתְּרוּ", "בְּפָרוֹ", "שֶׁלְגִּדְעוֹן."]) ∧
    (permitted true x = permitted false x ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x y : Bool) :
    (participant «rabbi-yohanan-b-marya» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «king-saul» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-jeremiah-thanksgiving» = true) ∧
    ((inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 54).take 7 = ["אִין", "מִן", "הָדָא", "לֵית", "שְׁמַע", "מִינָהּ", "כְּלוּם."] ∧
     (words.drop 66).take 5 = ["שֶׁבַע", "עֲבֵירוֹת", "הוּתְּרוּ", "בְּפָרוֹ", "שֶׁלְגִּדְעוֹן."]) ∧
    (((∀ g, permitted g x = true → permitted g y = true → g = true) ↔ x = false ∨ y = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.SamuelGideonAndTheInferenceFromExceptions
