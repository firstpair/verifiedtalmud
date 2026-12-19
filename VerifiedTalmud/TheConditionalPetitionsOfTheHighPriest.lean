import VerifiedTalmud.Catalog
/-! 5:2:5. The first preference is to avoid both decrees. Model the fallback requests independently, a place of Torah in exile and spending on commandments in case of loss. Their conjunction fails precisely when at least one decree lacks its requested qualification. The editorial translation prints the intervening petitions in an endnote. Locate the end of the Caesarea addition and check the transition to the distinct request that homes in Sharon not become graves. -/
namespace Talmud.TheConditionalPetitionsOfTheHighPriest
open Catalog

def words : List String := ["וּמִתְפַּלֵּל", "תְּפִילָּה", "קְצָרָה", "בַבַּיִת", "הַחִיצוֹן.", "וְכָךְ", "הָיְתָה", "תְפִילָּתוֹ", "שֶׁלְכֹּהֵן", "גָּדוֹל", "בְּיוֹם", "הַכִּיפּוּרִים", "בְצֵאתוֹ", "בְשָׁלוֹם", "מִן", "הַקּוֹדֶשׁ.", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "י״י", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבוֹתֵינוּ", "שֶׁלֹּא", "תֵצֵא", "עָלֵינוּ", "גָלוּת", "לֹא", "בַיּוֹם", "הַזֶּה", "וְלֹא", "בַשָּׁנָה", "הַזֹּאת.", "וְאִם", "יָצְאָה", "עָלֵינוּ", "גָלוּת", "בַּיּוֹם", "הַזֶּה", "אוֹ", "בַשָּׁנָה", "הַזֹּאת", "תְּהָא", "גָלוּתֵינוּ", "לְמָקוֹם", "שֶׁלְתּוֹרָה.", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "י״י", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבוֹתֵינוּ", "שֶׁלֹּא", "יֵצֵא", "עָלֵינוּ", "חִסָּרוֹן", "לֹא", "בַיּוֹם", "הַזֶּה", "וְלֹא", "בַשָּׁנָה", "הַזֹּאת.", "וְאִם", "יָצָא", "עָלֵינוּ", "חִסָּרוֹן", "בַּיּוֹם", "הַזֶּה", "אוֹ", "בַשָּׁנָה", "הַזֹּאת", "יְהֵא", "חֶסְרוֹנֵינוּ", "בְחִסָּרוֹן", "שֶׁלְמִצְווֹת.", "[יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "ה׳", "אֱלֹקֵינוּ", "וֵאלֹקֵי", "אֲבוֹתֵינוּ", "שֶׁתְּהֵא", "הַשָּׁנָה", "הַזֹּאת", "שְׁנַת", "זוֹל.", "שְׁנַת", "שׂוֹבַע.", "שְׁנַת", "מַשָּׂא", "וּמַתָּן.", "שְׁנַת", "גְּשׁוּמָה", "וּשְׁחוּנָה", "וּטְלוּלָה.", "וְשֶׁלֹּא", "יִצְטָרְכוּ", "עַמְּךָ", "יִשְׂרָאֵל", "אֵלּוּ", "לָאֵלּוּ.", "וְאַל", "תִּפְנֵה", "לִתְפִילַּת", "יוֹצְאֵי", "דְרָכִים.", "רַבָּנִן", "דְּקַסָרִין", "אָמְרִין.", "וְעַל", "עַמְּךָ", "יִשְׂרָאֵל", "שֶׁלֹּא", "יִגְבְּהוּ", "שְׂרָרָה", "זוּ", "עַל", "גַּב", "זוּ].", "וְעַל", "אַנְשֵׁי", "הַשָּׁרוֹן", "הָיָה", "אוֹמֵר.", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "י״י", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבוֹתֵינוּ", "שֶׁלֹּא", "יֵעָשׂוּ", "בָתֵּיהֶן", "קִבְרֵיהֶן."]

set_option maxRecDepth 4096
def petition (exile torah loss mitzvot : Bool) :=
  (!exile || torah) && (!loss || mitzvot)

theorem textualCase (e t l m : Bool) :
    ((words.drop 0).take 5 = ["וּמִתְפַּלֵּל", "תְּפִילָּה", "קְצָרָה", "בַבַּיִת", "הַחִיצוֹן."] ∧
     (words.drop 33).take 4 = ["וְאִם", "יָצְאָה", "עָלֵינוּ", "גָלוּת"] ∧
     (words.drop 42).take 4 = ["תְּהָא", "גָלוּתֵינוּ", "לְמָקוֹם", "שֶׁלְתּוֹרָה."] ∧
     (words.drop 63).take 4 = ["וְאִם", "יָצָא", "עָלֵינוּ", "חִסָּרוֹן"] ∧
     (words.drop 72).take 4 = ["יְהֵא", "חֶסְרוֹנֵינוּ", "בְחִסָּרוֹן", "שֶׁלְמִצְווֹת."]) ∧
    (petition e t l m = false ↔ (e = true ∧ t = false) ∨ (l = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> cases l <;> cases m <;> decide

theorem consequence  :
    ((words.drop 76).take 3 = ["[יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ"] ∧
     (words.drop 88).take 2 = ["שְׁנַת", "שׂוֹבַע."] ∧
     (words.drop 103).take 5 = ["וְאַל", "תִּפְנֵה", "לִתְפִילַּת", "יוֹצְאֵי", "דְרָכִים."] ∧
     (words.drop 108).take 3 = ["רַבָּנִן", "דְּקַסָרִין", "אָמְרִין."] ∧
     (words.drop 120).take 1 = ["זוּ]."] ∧
     (words.drop 121).take 3 = ["וְעַל", "אַנְשֵׁי", "הַשָּׁרוֹן"] ∧
     (words.drop 133).take 4 = ["שֶׁלֹּא", "יֵעָשׂוּ", "בָתֵּיהֶן", "קִבְרֵיהֶן."]) ∧
    (words[120]? = some "זוּ]." ∧ words[121]? = some "וְעַל" ∧ words[122]? = some "אַנְשֵׁי" ∧ words[123]? = some "הַשָּׁרוֹן" ∧ words.length = 137) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Talmud.TheConditionalPetitionsOfTheHighPriest
