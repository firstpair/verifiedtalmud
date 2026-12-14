import VerifiedTalmud.Catalog
/-! 10:2:10–11. 1 is the wall of the Temple and 2 the walls of his heart. The first reading is that of Rabbi Ḥinena bar Pappa, linked here to the catalog’s Rabbi Ḥanina bar Pappa. Add the three numerals of the phrase. -/
namespace Talmud.WallsOfTheTempleOrTheHeart
open Catalog

def paragraph10 : List String := ["רִבִּי", "חִינְנְא", "בַּר", "פַּפָּא", "אָמַר.", "נָתַן", "עֵינָיו", "בְּקִירוֹת", "בֵּית", "הַמִּקְדָּשׁ.", "בְּתִתָּם", "סִיפָּם", "אֶת", "סִיפִּי", "וּמְזוּזָתָם", "אֵצֶל", "מְזוּזָתִי", "וְהַקִּיר", "בֵּינִי", "וּבֵינֵיהֶן.", "בְּנֵי", "אָדָם", "גְּדוֹלִים", "הָיוּ", "וְלֹא", "הָיוּ", "יְכוֹלִין", "לַעֲלוֹת", "ולְהִתְפַּלֵּל", "בָּכָל", "שָׁעָה", "וְהָיוּ", "מִתְפַּלְּלִין", "בְּתוֹךְ", "בָּתֵּיהֶם.", "וְהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מַעֲלֶה", "עֲלֵיהֶן", "כְּאִילּוּ", "נִתְפַּלְלוּ", "בְּבֵית", "הַמִּקְדָּשׁ.", "אֲבוֹתַיי", "שֶׁעָשׂוּ", "לָךְ", "אֶת", "כָּל", "הַשְּׁבָח", "הַזֶּה", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה", "שֶׁתִּתֵּן", "לִי", "אֶת", "נַפְשִׁי."]
def paragraph11 : List String := ["וְרַבָּנִין", "אָמְרִין.", "נָתַן", "עֵינָיו", "בְּקִירוֹת", "לִבּוֹ.", "שֶׁנֶּאֱמַר", "מֵעַי", "מֵעַי", "אוֹחִילָה", "קִירוֹת", "לִיבִּי", "הוֹמֶה", "לִּי", "לִבִּי", "לֹא", "אַחֲרִישׁ.", "אָמַר", "לְפָנָיו.", "רִבּוֹן", "הָעוֹלָמִים.", "חִיזַּרְתִּי", "עַל", "מָאתַיִם", "וְאַרְבָּעִים", "וּשְׁמוֹנֶה", "אֵיבָרִים", "שֶׁנָּתַתָּה", "בִּי", "וְלֹא", "מָצָאתִי", "שֶׁהִכְעַסְתִּי", "אוֹתְךָ", "בְּאֶחָד", "מֵהֶן.", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה", "תִּינָּתֵן", "לִי", "נַפְשִׁי."]

def words : List String := paragraph10 ++ paragraph11
abbrev reading (rabbis : Bool) : Nat := if rabbis then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 3 = ["חִינְנְא", "בַּר", "פַּפָּא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 5 = ["נָתַן", "עֵינָיו", "בְּקִירוֹת", "בֵּית", "הַמִּקְדָּשׁ."]) ∧
    (reading false = 1 ∧ reading true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h f e : Nat) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 80).take 6 = ["חִיזַּרְתִּי", "עַל", "מָאתַיִם", "וְאַרְבָּעִים", "וּשְׁמוֹנֶה", "אֵיבָרִים"]) ∧
    (h = 200 → f = 40 → e = 8 → h + f + e = 248) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WallsOfTheTempleOrTheHeart
